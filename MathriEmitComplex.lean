/-
Print the certified complex functions (`Mathri.Complex.Registry`) as C into `DIR` (`c/` in the
repository, where it is committed):

* `mathri_complex.h`: the public names `mathri_<cfunc>_peN` (`_pnN`, `_pnNk`), of `float _Complex` and `double _Complex`;
* `complex/<cfunc>.c`: the program `mathri_impl_<cfunc>_peM` on the parts of its arguments, behind the
  rounding-mode guard, the functions only it calls, and the public names that run it.

A program that has a second one for the directed modes (`Mathri.Complex.alts`) runs it there in the
caller's mode, the others change the mode to round-to-nearest. Such a second program may leave a
band of the arguments (`Mathri.Complex.Guard`) to the first one, which then changes the mode there.

A program calls the correctly rounded real functions by their public names (`Mathri.Emit.publicCR?`):
its theorem holds whatever certified program runs behind them, so there is one C text for the targets
with FMA and without, but for the kernel of `sincos` (`Mathri.Complex.Reals.sincos`), which is part of
the complex function's file, under `#if MATHRI_FMA` in two versions. The real library itself is printed by `mathri-emit`, before: a table that has a
file there (`DIR/table`) is not printed again, the program reads that one.

Usage: lake build Mathri.Complex.Inst Mathri.Complex.InstM Mathri.Complex.Registry, then
lake env lean --run MathriEmitComplex.lean DIR
-/
import Mathri.Emit.C
import Mathri.Registry.Tables
import Mathri.Complex.Registry
import Mathri.Complex.Inst
import Mathri.Complex.InstM

open Mathri Mathri.IR Mathri.Emit Mathri.Complex

/-- The largest `N` of the public names, as for the real functions (`Mathri.grid`). -/
def gridTop (is64 : Bool) : Nat := if is64 then 51 else 22

/-- The tables of the real library, by name (`tab_<name>`), as its files hold them. -/
abbrev LibTabs := Std.HashMap String String

/-- `funs[start:]` without the tables of the real library, which `internal.h` declares. -/
def ownFuns (lib : LibTabs) (funs : Funs) (start : Nat) : Except String Funs :=
  (funs.extract start funs.size).filterM fun f => do
    let some text := lib[f.name]? | return true
    if (text.splitOn (f.proto ++ f.body)).length = 1 then
      throw s!"table {f.name}: other contents in the library. Run mathri-emit first."
    return false

structure Sg where
  is64 : Bool
  /-- The C parameters, by part. -/
  ps : List String
  /-- The last parameter is an `int64_t`. -/
  int : Bool := false

def Sg.sfx (s : Sg) : String := if s.int then "_n" else if s.ps.length = 4 then "_2" else ""

/-- The definition of a program `struct mathri_c32 name(float x, …)`, the functions it calls before it.
`any`: the program the directed modes run instead (`MATHRI_RM_ALT`); without it they change the mode.
`out`: the arguments on which they change it all the same.
`tries`: `any` is partial, and they change the mode where a part of its result is NaN
(`name__try`).
`guard := false` prints such a program itself, which nothing calls with `-DMATHRI_RM_GUARD=0`.
`funs`: the functions the file already holds, which are not printed again; returned with the new
ones. -/
def defnC (tabs : TabNames) (lib : LibTabs) {Γ : List Ty} {t : Ty} (s : Sg) (name : String) (body : Exp Γ t)
    (any : Option String := none) (guard : Bool := true) (out : Option Guard := none)
    (tries : Bool := false) (funs : Funs := #[]) : Except String (String × Funs) := do
  let body := Lower.lower body
  if ownFail body then throw s!"{name}: a program that can fail"
  let tag := if s.is64 then "mathri_c64" else "mathri_c32"
  let T := if s.is64 then "double" else "float"
  let names := if s.int then s.ps.dropLast ++ ["n_u"] else s.ps
  let (lines, st) ← (bodyLines body (names.reverse.map ([·])) (some tag)).run
    { funs, tabs, taken := Std.HashSet.ofList (s.ps ++ names) }
  let conv := if s.int then #["const uint64_t n_u = (uint64_t)n;"] else #[]
  let lines := tidy (skPool st.sk st.dk lines ++ conv ++ lines)
  let decl := ", ".intercalate <| s.ps.map fun p => s!"{if s.int && p == "n" then "int64_t" else T} {p}"
  let macro_ := if s.int then "MATHRI_RM_RETRYRI3" else if s.ps.length = 4 then "MATHRI_RM_RETRYR4"
    else "MATHRI_RM_RETRYR2"
  let ity := if s.int then "int64_t, " else ""
  let args := ", ".intercalate s.ps
  let retry := if guard && (any.isNone || out.isSome || tries) then
    s!"{macro_}(static MATHRI_NOINLINE, struct {tag}, {T}, {ity}{name})\n" else ""
  let word (w : BitVec 64) := "0x" ++ String.ofList (Nat.toDigits 16 w.toNat) ++ "ULL"
  let wrap := match any with
    | some g => if !tries then "" else
      s!"#if MATHRI_RM_GUARD\nstatic MATHRI_NOINLINE struct {tag} {name}__try({decl}) \{\n" ++
      s!"  const struct {tag} r = {g}({args});\n" ++
      s!"  return mathri_expect(r.re == r.re && r.im == r.im, 1) ? r : {name}__rn({args});\n}\n#endif\n"
    | none => ""
  let any := if tries then any.map (fun _ => name ++ "__try") else any
  let entry := match any with
    | some g => match out with
      | none => s!"  MATHRI_RM_ALT({g}, {args});\n"
      | some o =>
        let t := if o.onY then s.ps.getD 1 "y" else s.ps.getD 0 "x"
        "#if MATHRI_RM_GUARD\n" ++
        "  if (mathri_expect(MATHRI_RM_NOT_RN(), 0)) /* that mode's program, but in the band */\n" ++
        s!"    return mathri_low64(mathri_bits64({t}), 63) - {word o.lo} < {word (o.hi - o.lo)}\n" ++
        s!"      ? {name}__rn({args}) : {g}({args});\n#endif\n"
    | none => if guard then s!"  MATHRI_RM_ENTRY({name}, {args});\n" else ""
  let body := retry ++ wrap ++
    s!"static MATHRI_NOINLINE {if guard then "" else "MATHRI_UNUSED "}struct {tag} {name}({decl}) \{\n" ++
    "  MATHRI_FP_EXCEPT\n" ++ entry ++
    "\n".intercalate (indent lines).toList ++ "\n}\n"
  return (newFuns (← ownFuns lib st.funs funs.size) 0 ++ body, st.funs)

def sgOf : {Fn : Type} → Shape Fn → Sg
  | _, .z32 => ⟨false, ["x", "y"], false⟩
  | _, .z64 => ⟨true, ["x", "y"], false⟩
  | _, .zz32 => ⟨false, ["x", "y", "u", "v"], false⟩
  | _, .zz64 => ⟨true, ["x", "y", "u", "v"], false⟩
  | _, .zn32 => ⟨false, ["x", "y", "n"], true⟩
  | _, .zn64 => ⟨true, ["x", "y", "n"], true⟩

def nameOf' : {Fn : Type} → Shape Fn → Fn → String
  | _, .z32, f => f.name
  | _, .z64, f => f.name
  | _, .zz32, f => f.name
  | _, .zz64, f => f.name
  | _, .zn32, f => f.name
  | _, .zn64, f => f.name

def codeOf (tabs : TabNames) (lib : LibTabs) : {Fn : Type} → Shape Fn → Fn → String → Option String → Bool → Option Guard → Bool →
    Funs → Except String (String × Funs)
  | _, .z32, f, n, a, g, o, t, u => defnC tabs lib (sgOf .z32) n f.body a g o t u
  | _, .z64, f, n, a, g, o, t, u => defnC tabs lib (sgOf .z64) n f.body a g o t u
  | _, .zz32, f, n, a, g, o, t, u => defnC tabs lib (sgOf .zz32) n f.body a g o t u
  | _, .zz64, f, n, a, g, o, t, u => defnC tabs lib (sgOf .zz64) n f.body a g o t u
  | _, .zn32, f, n, a, g, o, t, u => defnC tabs lib (sgOf .zn32) n f.body a g o t u
  | _, .zn64, f, n, a, g, o, t, u => defnC tabs lib (sgOf .zn64) n f.body a g o t u

/-- The program of the directed modes, as C before the program, and its name. -/
def altCode (tabs : TabNames) (lib : LibTabs) (e : Entry) (impl : String) (alts : List AltEntry) :
    Except String (String × Option String × Option Guard × Bool × Funs) := do
  let some a := alts.find? (·.F.name == e.F.name) | return ("", none, none, false, #[])
  unless a.p == e.impl.p do throw s!"{e.F.name}: the alternative program is at another accuracy"
  let name := impl ++ "_any"
  let (code, funs) ← codeOf tabs lib a.shape a.alt.fn name none false none false #[]
  return (s!"/* {name}: for the directed modes, in the caller's mode.\n   Lean: {a.alt.theorem_} */\n" ++
    code ++ "\n", some name, a.alt.out, a.alt.tries, funs)

/-- The lines without the guards `#if MATHRI_FMA` of the functions with an FMA. -/
def unguard : List String → List String :=
  go []
where
  /-- `ifs`: of each open `#if`, whether it is such a guard. -/
  go (ifs : List Bool) : List String → List String
    | [] => []
    | l :: ls =>
      if l == "#if MATHRI_FMA" then go (true :: ifs) ls
      else if l.startsWith "#if" then l :: go (false :: ifs) ls
      else if l.startsWith "#endif" then
        if ifs.head? == some true then go ifs.tail ls else l :: go ifs.tail ls
      else l :: go ifs ls

/-- `a` for targets with FMA and `b` for the others: one text where they agree, the lines that differ
under `#if MATHRI_FMA`. -/
def byFma (a b : String) : String :=
  if a == b then a else
  let x := unguard (a.splitOn "\n")
  let y := b.splitOn "\n"
  let common (u v : List String) := (u.zip v).takeWhile (fun (p, q) => p == q) |>.length
  let i := common x y
  let j := min (common x.reverse y.reverse) (min x.length y.length - i)
  let mid (l : List String) := (l.drop i).take (l.length - i - j)
  "\n".intercalate (x.take i ++ ["#if MATHRI_FMA"] ++ mid x ++ ["#else"] ++ mid y ++ ["#endif"] ++
    x.drop (x.length - j))

def gen : String := "/* Generated by MathriEmitComplex.lean. Do not edit. */\n"

/-- The families with a second name: `clogp1` for `clog1p`, as C23 has `logp1`. -/
def aliasesC (f : String) : List String := match f with
  | "clog1p" => ["clogp1"]
  | "clog1pf" => ["clogp1f"]
  | _ => []

def bitsC (s : Sg) : String := if s.is64 then "64" else "32"

/-- How a program's error is measured, from the suffix of its name: `_peN`, `_pnN` or `_pnNk`. -/
inductive ErrKind where
  /-- `2^N` ulp of each part. -/
  | each
  /-- `2^N` ulp of the modulus. -/
  | norm
  /-- `2^N (1 + κ)` ulp of the modulus, `κ` the condition. -/
  | cond

/-- The suffix at `N`. -/
def ErrKind.sfx (a : ErrKind) (n : Nat) : String := match a with
  | .each => s!"pe{n}"
  | .norm => s!"pn{n}"
  | .cond => s!"pn{n}k"

def kindOf (e : Entry) : Except String ErrKind :=
  let n := nameOf' e.shape e.impl.fn
  match [ErrKind.each, .norm, .cond].find? fun a => n == s!"mathri_{e.F.name}_{a.sfx e.impl.p.toNat}" with
  | some a => .ok a
  | none => .error s!"{n}: not a name of {e.F.name} at 2^{e.impl.p}"

/-- The bound, for the comment of the program. -/
def ErrKind.bound (a : ErrKind) (n : Nat) : String := match a with
  | .each => s!"each part within 2^{n} ulp"
  | .norm => s!"each part within 2^{n} ulp of the modulus"
  | .cond => s!"each part within 2^{n} (1 + k) ulp of the modulus, k the condition"

/-- The public names of `f` at `p` and up. -/
def namesOf (e : Entry) (a : ErrKind) (what : String) (extra : String := "") : String :=
  let s := sgOf e.shape
  let p := e.impl.p.toNat
  String.join <| (e.F.name :: aliasesC e.F.name).map fun f =>
    s!"MATHRI_CGRID{bitsC s}_{a.sfx p}({what}{bitsC s}{s.sfx}, {f}{extra})\n"

def oneFile (tabs : TabNames) (lib : LibTabs) (e : Entry) (alts : List AltEntry) : Except String String := do
  let p := e.impl.p.toNat
  let a ← kindOf e
  let impl := s!"mathri_impl_{e.F.name}_{a.sfx p}"
  let (before, any, out, tries, funs) ← altCode tabs lib e impl alts
  let (code, _) ← codeOf tabs lib e.shape e.impl.fn impl any true out tries funs
  return gen ++ "#include \"../complex_internal.h\"\n\n" ++ before ++
    s!"/* {impl}: {a.bound p}.\n   Lean: {e.impl.theorem_} */\n" ++ code ++ "\n" ++
    namesOf e a "MATHRI_CDEF" s!", {impl}"

/-- `MATHRI_CGRID32_peN(D, …)`: `D(…, peN)` and every larger one; `_pnN` and `_pnNk` alike. -/
def grids : String := Id.run do
  let mut s := ""
  for is64 in [false, true] do
    let b := if is64 then "64" else "32"
    let top := gridTop is64
    for a in [ErrKind.each, .norm, .cond] do
      for i in List.range (top + 1) do
        let next := if i = top then "" else s!" MATHRI_CGRID{b}_{a.sfx (i + 1)}(D, __VA_ARGS__)"
        s := s ++ s!"#define MATHRI_CGRID{b}_{a.sfx i}(D, ...) D({a.sfx i}, __VA_ARGS__){next}\n"
  return s

def header (es : List Entry) : Except String String := do
  let decls ← es.mapM fun e => do
    return s!"/* {e.F.name}: {e.F.doc}\n   Lean: {e.impl.theorem_} */\n" ++ namesOf e (← kindOf e) "MATHRI_CDECL" ++ "\n"
  return gen ++ "/* The complex functions of mathri, C99 and later (not C++), by the ISO C
   names <f> below. The suffix says how the error is measured; each function has one kind.
   mathri_<f>_peN: the real and the imaginary part are each within 2^N ulp of the part of the exact
     value, in ulps of that part (as in GNU MPC).
   mathri_<f>_pnN: each part is within 2^N ulp of the part of the exact value v, in ulps of |v|. A part
     much smaller than |v| may have no correct digit.
   mathri_<f>_pnNk: as _pnN, within 2^N (1 + k) ulp of |v|, k the condition given at the function. */
#ifndef MATHRI_COMPLEX_H
#define MATHRI_COMPLEX_H
#include <stdint.h>

/* MATHRI_CGRID32_peN(D, f) and MATHRI_CGRID64_peN(D, f) apply D(a, f) to the accuracies a = peN and
   up; pnN and pnNk alike. */
" ++ grids ++ "
#define MATHRI_CDECL32(a, f) float _Complex mathri_##f##_##a(float _Complex z);
#define MATHRI_CDECL64(a, f) double _Complex mathri_##f##_##a(double _Complex z);
#define MATHRI_CDECL32_2(a, f) float _Complex mathri_##f##_##a(float _Complex z, float _Complex w);
#define MATHRI_CDECL64_2(a, f) double _Complex mathri_##f##_##a(double _Complex z, double _Complex w);
#define MATHRI_CDECL32_n(a, f) float _Complex mathri_##f##_##a(float _Complex z, int64_t n);
#define MATHRI_CDECL64_n(a, f) double _Complex mathri_##f##_##a(double _Complex z, int64_t n);

" ++ String.join decls ++
  "#endif\n"

def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | IO.eprintln "usage: MathriEmitComplex.lean DIR"; return 2
  let dir := System.FilePath.mk dir
  let es := entries reals realsM
  let esNf := entries realsNoFma realsM
  let tabs ← match TabNames.ofList Mathri.Registry.tables with
    | .ok t => pure t
    | .error m => IO.eprintln s!"Registry.tables: {m}"; return 1
  let mut lib : LibTabs := {}
  for (n, _) in Mathri.Registry.tables do
    let f := dir / "table" / s!"{n}.c"
    if ← f.pathExists then lib := lib.insert s!"tab_{n}" ((← IO.FS.readFile f).replace "\r\n" "\n")
  let sub := dir / "complex"
  if ← sub.pathExists then
    for f in ← sub.readDir do
      if f.path.extension == some "c" then IO.FS.removeFile f.path
  IO.FS.createDirAll sub
  let mut seen : List String := []
  for (e, eNf) in es.zip esNf do
    if seen.contains e.F.name then IO.eprintln s!"{e.F.name}: twice"; return 1
    seen := e.F.name :: seen
    match oneFile tabs lib e (alts realsM), oneFile tabs lib eNf (alts realsM) with
    | .ok s, .ok s' => IO.FS.writeFile (sub / s!"{e.F.name}.c") (byFma s s')
    | .error m, _ | _, .error m => IO.eprintln s!"{e.F.name}: {m}"; return 1
  match header es with
  | .ok s => IO.FS.writeFile (dir / "mathri_complex.h") s; return 0
  | .error m => IO.eprintln m; return 1

/-! What it prints rests on Lean's three axioms and `Mathri.TMD.*` alone, as `MathriEmit` checks. -/

open Lean Elab Command in
run_cmd do
  let ok (a : Name) : Bool :=
    a == ``propext || a == ``Classical.choice || a == ``Quot.sound || (`Mathri.TMD).isPrefixOf a
  let bad := (← collectAxioms ``main).filter (!ok ·)
  unless bad.isEmpty do throwError m!"axioms: {bad}"
