# `mathri_log1pf_*`: binary32 `log(1 + x)`

C23 also names it `logp1f`: every `mathri_log1pf_<a>` is also exported as `mathri_logp1f_<a>`, the same program (`Mathri.Emit.Library.aliases`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `log1pf` | (0, π/2] | 40.9 / 7.0 | 41.2 / 7.0 | 41.2 / 7.0 | 41.2 / 7.0 |
| | All (log-uniform) | 34.6 / 16.5 | 34.7 / 16.5 | 34.7 / 16.4 | 34.6 / 16.5 |
| glibc `log1pf` | (0, π/2] | 84.1 / 28.9 | 84.2 / 28.8 | 84.1 / 28.8 | 84.4 / 28.6 |
| | All (log-uniform) | 53.2 / 28.4 | 53.0 / 28.5 | 53.2 / 28.4 | 53.1 / 28.2 |
| musl `log1pf` | (0, π/2] | 74.6 / 15.7 | 74.8 / 15.7 | 74.7 / 15.7 | 74.7 / 15.7 |
| | All (log-uniform) | 44.5 / 17.5 | 44.6 / 18.0 | 44.7 / 18.1 | 44.6 / 18.1 |
| LLVM-libc `log1pf` | (0, π/2] | 57.3 / 21.1 | 56.9 / 20.8 | 56.9 / 20.8 | 56.9 / 20.8 |
| | All (log-uniform) | 55.1 / 30.8 | 54.7 / 30.5 | 54.7 / 30.6 | 54.8 / 30.6 |
| CORE-MATH `log1pf` | (0, π/2] | 48.1 / 8.4 | 48.6 / 9.4 | 48.6 / 9.4 | 48.6 / 9.4 |
| | All (log-uniform) | 37.4 / 18.7 | 37.2 / 19.0 | 37.2 / 18.9 | 37.2 / 19.0 |
| Metallic `log1pf` | (0, π/2] | 60.2 / 16.2 | 60.1 / 16.2 | 60.0 / 16.2 | 60.1 / 16.2 |
| | All (log-uniform) | 60.0 / 16.2 | 59.9 / 16.2 | 60.3 / 16.2 | 59.9 / 16.2 |
| pxfm `f_log1pf` | (0, π/2] | 46.1 / 7.7 | 46.1 / 8.2 | 46.1 / 8.2 | 46.0 / 8.2 |
| | All (log-uniform) | 46.1 / 15.3 | 46.2 / 15.6 | 46.1 / 15.7 | 46.0 / 15.6 |
| `mathri_log1pf_cr` | (0, π/2] | 40.2 / 5.5<br>(56.5 / 9.0) | 40.3 / 5.7<br>(56.5 / 9.0) | 40.3 / 5.7<br>(56.5 / 9.0) | 40.3 / 5.7<br>(56.6 / 9.0) |
| | All (log-uniform) | 44.2 / 18.8<br>(52.2 / 18.9) | 44.4 / 18.8<br>(52.1 / 18.8) | 44.2 / 18.7<br>(52.2 / 18.8) | 44.3 / 18.7<br>(52.3 / 18.8) |
| `mathri_log1pf_cr_x4` | (0, π/2] | 69.8 / 7.7<br>(70.1 / 7.7) | 69.8 / 7.6<br>(69.8 / 7.6) | 70.0 / 7.6<br>(69.6 / 7.6) | 69.9 / 7.6<br>(69.7 / 7.6) |
| | All (log-uniform) | 72.0 / 9.1<br>(72.0 / 9.1) | 71.8 / 9.1<br>(71.8 / 9.1) | 72.0 / 9.1<br>(72.0 / 9.1) | 71.8 / 9.1<br>(72.0 / 9.1) |
| `mathri_log1pf_cr_x8` | (0, π/2] | 104 / 7.4<br>(104 / 7.5) | 104 / 7.5<br>(104 / 7.7) | 105 / 7.5<br>(104 / 7.7) | 104 / 7.6<br>(104 / 7.6) |
| | All (log-uniform) | 107 / 8.5<br>(105 / 8.5) | 107 / 8.5<br>(107 / 8.5) | 107 / 8.5<br>(107 / 8.6) | 107 / 8.5<br>(107 / 8.6) |
| `mathri_log1pf_cr_x16` | (0, π/2] | 146 / 7.8<br>(145 / 7.7) | 146 / 7.6<br>(146 / 8.0) | 146 / 7.8<br>(146 / 8.1) | 146 / 7.7<br>(146 / 7.9) |
| | All (log-uniform) | 163 / 8.3<br>(164 / 8.4) | 162 / 8.3<br>(166 / 9.0) | 163 / 8.6<br>(166 / 8.9) | 163 / 8.4<br>(166 / 9.0) |
| `mathri_log1pf_cr_v_x4` | (0, π/2] | 63.8 / 6.7<br>(71.1 / 7.5) | 63.6 / 6.6<br>(71.1 / 7.5) | 63.7 / 6.6<br>(71.1 / 7.5) | 63.7 / 6.6<br>(71.0 / 7.5) |
| | All (log-uniform) | 69.9 / 10.6<br>(76.7 / 11.4) | 140 / 30.4<br>(146 / 32.4) | 140 / 30.4<br>(146 / 32.5) | 140 / 30.4<br>(146 / 32.4) |
| `mathri_log1pf_cr_v_x8` | (0, π/2] | 89.8 / 6.7<br>(98.0 / 7.3) | 89.7 / 6.8<br>(97.6 / 7.4) | 89.6 / 6.8<br>(97.7 / 7.4) | 89.7 / 6.8<br>(97.8 / 7.4) |
| | All (log-uniform) | 104 / 9.7<br>(116 / 10.8) | 240 / 27.8<br>(249 / 29.0) | 239 / 27.8<br>(249 / 29.1) | 239 / 27.9<br>(249 / 29.1) |
| `mathri_log1pf_cr_v_x16` | (0, π/2] | 114 / 6.4<br>(125 / 7.0) | 114 / 6.3<br>(125 / 7.0) | 114 / 6.4<br>(125 / 7.0) | 114 / 6.4<br>(125 / 7.0) |
| | All (log-uniform) | 165 / 9.6<br>(184 / 10.8) | 395 / 24.1<br>(412 / 25.3) | 395 / 24.1<br>(412 / 25.2) | 393 / 24.1<br>(413 / 25.3) |
| `mathri_log1pf_p0` | (0, π/2] | 46.1 / 7.0<br>(51.2 / 7.5) | 59.0 / 9.0<br>(64.4 / 10.0) | 58.9 / 9.0<br>(64.4 / 10.0) | 59.0 / 9.0<br>(64.5 / 10.0) |
| | All (log-uniform) | 37.4 / 18.4<br>(39.1 / 18.6) | 43.8 / 19.2<br>(45.1 / 19.6) | 43.6 / 19.1<br>(45.3 / 19.7) | 43.5 / 19.2<br>(45.5 / 19.7) |
| `mathri_log1pf_p0_x4` | (0, π/2] | 58.8 / 5.4<br>(62.6 / 6.0) | 72.0 / 7.8<br>(75.9 / 8.6) | 73.0 / 7.8<br>(76.7 / 8.6) | 72.0 / 7.8<br>(76.8 / 8.7) |
| | All (log-uniform) | 59.0 / 6.5<br>(63.0 / 6.8) | 71.8 / 8.5<br>(75.8 / 9.2) | 71.7 / 8.6<br>(75.9 / 9.2) | 71.7 / 8.5<br>(76.0 / 9.2) |
| `mathri_log1pf_p0_x8` | (0, π/2] | 83.0 / 5.4<br>(88.1 / 5.9) | 106 / 7.7<br>(111 / 8.4) | 106 / 7.7<br>(111 / 8.3) | 106 / 7.7<br>(115 / 8.4) |
| | All (log-uniform) | 85.0 / 5.7<br>(90.3 / 6.2) | 108 / 8.0<br>(113 / 8.6) | 108 / 8.0<br>(113 / 8.6) | 108 / 8.0<br>(113 / 8.6) |
| `mathri_log1pf_p0_x16` | (0, π/2] | 110 / 5.4<br>(123 / 6.1) | 149 / 7.7<br>(152 / 7.8) | 144 / 7.6<br>(152 / 7.8) | 148 / 7.8<br>(151 / 7.9) |
| | All (log-uniform) | 114 / 5.7<br>(125 / 6.3) | 150 / 7.8<br>(162 / 8.6) | 152 / 7.8<br>(161 / 8.1) | 151 / 7.8<br>(163 / 8.2) |
| `mathri_log1pf_p6_x4` | (0, π/2] | 43.2 / 2.8<br>(56.8 / 3.5) | 71.7 / 7.8<br>(69.8 / 7.7) | 71.7 / 7.8<br>(69.8 / 7.7) | 71.7 / 7.8<br>(69.6 / 7.7) |
| | All (log-uniform) | 80.9 / 13.1<br>(86.0 / 13.6) | 71.8 / 8.7<br>(71.7 / 9.2) | 71.7 / 8.7<br>(71.7 / 9.2) | 71.7 / 8.7<br>(71.8 / 9.2) |
| `mathri_log1pf_p6_x8` | (0, π/2] | 67.2 / 3.0<br>(82.8 / 3.8) | 122 / 8.1<br>(119 / 8.2) | 122 / 8.1<br>(119 / 8.4) | 122 / 8.1<br>(119 / 8.3) |
| | All (log-uniform) | 108 / 9.2<br>(115 / 10.2) | 123 / 8.4<br>(122 / 9.0) | 123 / 8.4<br>(122 / 9.0) | 123 / 8.4<br>(122 / 9.0) |
| `mathri_log1pf_p6_x16` | (0, π/2] | 75.2 / 3.0<br>(91.1 / 3.5) | 165 / 8.2<br>(160 / 8.6) | 165 / 8.3<br>(160 / 8.7) | 166 / 8.2<br>(160 / 8.6) |
| | All (log-uniform) | 159 / 8.5<br>(179 / 9.8) | 164 / 8.0<br>(181 / 9.3) | 167 / 8.3<br>(181 / 9.5) | 166 / 8.2<br>(180 / 9.5) |
| `mathri_log1pf_p16` | (0, π/2] | 35.7 / 5.0<br>(41.4 / 5.5) | 59.4 / 11.0<br>(56.7 / 11.1) | 59.4 / 11.0<br>(56.6 / 11.1) | 59.4 / 11.0<br>(56.6 / 11.1) |
| | All (log-uniform) | 35.0 / 19.4<br>(37.3 / 19.4) | 43.3 / 20.2<br>(50.5 / 20.0) | 43.4 / 20.4<br>(50.6 / 20.0) | 43.4 / 20.3<br>(50.5 / 20.0) |
| `mathri_log1pf_p16_x4` | (0, π/2] | 41.6 / 2.4<br>(40.8 / 2.7) | 71.8 / 7.8<br>(69.7 / 7.7) | 71.6 / 7.8<br>(69.7 / 7.7) | 71.9 / 7.8<br>(69.8 / 7.7) |
| | All (log-uniform) | 80.9 / 13.0<br>(84.2 / 13.5) | 71.7 / 8.6<br>(71.7 / 9.2) | 71.8 / 8.7<br>(71.7 / 9.2) | 71.7 / 8.7<br>(71.7 / 9.2) |
| `mathri_log1pf_p16_x8` | (0, π/2] | 63.4 / 2.6<br>(64.0 / 2.9) | 122 / 8.1<br>(120 / 8.4) | 122 / 8.2<br>(120 / 8.5) | 122 / 8.2<br>(119 / 8.2) |
| | All (log-uniform) | 106 / 9.0<br>(112 / 9.5) | 123 / 8.3<br>(122 / 9.1) | 123 / 8.3<br>(122 / 9.0) | 123 / 8.4<br>(121 / 9.0) |
| `mathri_log1pf_p16_x16` | (0, π/2] | 69.5 / 2.6<br>(74.0 / 2.8) | 161 / 7.9<br>(160 / 8.2) | 163 / 7.8<br>(159 / 8.3) | 164 / 8.0<br>(161 / 8.3) |
| | All (log-uniform) | 151 / 8.0<br>(164 / 9.0) | 165 / 8.0<br>(180 / 9.3) | 166 / 8.0<br>(180 / 9.4) | 167 / 8.0<br>(181 / 9.6) |
| `mathri_log1pf_in` | (0, π/2] | 59.5 / 10.3<br>(65.5 / 10.7) | 74.9 / 13.1<br>(74.8 / 13.2) | 74.9 / 13.1<br>(74.8 / 13.1) | 75.0 / 13.1<br>(74.8 / 13.2) |
| | All (log-uniform) | 53.4 / 20.6<br>(57.2 / 20.9) | 72.5 / 23.2<br>(72.7 / 23.1) | 72.5 / 23.2<br>(72.7 / 23.1) | 72.5 / 23.2<br>(72.5 / 23.1) |
| `mathri_log1pf_in_x4` | (0, π/2] | 71.7 / 8.3<br>(77.2 / 9.1) | 103 / 11.8<br>(103 / 11.8) | 103 / 11.7<br>(103 / 11.8) | 103 / 11.8<br>(103 / 11.8) |
| | All (log-uniform) | 83.7 / 11.5<br>(89.2 / 12.0) | 139 / 21.9<br>(139 / 21.9) | 139 / 21.9<br>(139 / 22.0) | 139 / 21.9<br>(136 / 22.0) |
| `mathri_log1pf_in_x8` | (0, π/2] | 102 / 8.2<br>(115 / 8.7) | 130 / 12.2<br>(130 / 12.3) | 130 / 12.2<br>(130 / 12.2) | 130 / 12.2<br>(130 / 12.2) |
| | All (log-uniform) | 124 / 10.6<br>(137 / 11.3) | 199 / 23.0<br>(200 / 23.2) | 199 / 23.1<br>(201 / 23.2) | 199 / 23.0<br>(201 / 23.3) |
| `mathri_log1pf_in_x16` | (0, π/2] | 143 / 8.0<br>(150 / 8.3) | 199 / 12.0<br>(199 / 12.0) | 199 / 12.0<br>(198 / 11.9) | 199 / 12.0<br>(198 / 12.1) |
| | All (log-uniform) | 160 / 9.0<br>(174 / 9.8) | 386 / 23.6<br>(381 / 23.3) | 387 / 23.7<br>(382 / 23.4) | 387 / 23.7<br>(381 / 23.3) |

With FMA the scalar `mathri_log1pf_cr` has a faster program since these timings were taken; [logf.md](logf.md#the-fast-path-with-fma) times it on another machine.

## Programs

Every operation of the kernels below is binary64 and rounds in the caller's mode. `X` is `x` in
binary64, `ux` the word of `x`, `a = |x|`.

### `mathri_log1pf_cr` (CellPoly, one program for every mode, no FMA)

`Mathri/Log1p/F32/CR/Fn.lean`:

    2^-25 ≤ a, -1 < x < ∞ (one test):  the reduction below, then
                        r = (m - tj)·IT[j],  kd = e
                        s = r + r²·((c2 + r·c3 + r²·(c4 + r·c5)) + r⁴·c6)    Estrin
                        K = (kd·L2H + LH[j]) + ((kd·L2L + LL[j]) + s)
                        rnd(K), behind the exceptions
    a < 2^-25:          rnd(X·(x > 0 ? 1 - 2^-26 : 1 + 2^-26))       exact product
    +∞: +∞;  -1: x / +0 = -∞ (divide-by-zero);  x < -1, -∞: NaN (invalid);  NaN: NaN

* **The reduction** (`Mathri/Log1p/F32/FastRed.lean`, `lpFastRed_spec`), shared with `p0`, has no
  division: `z = 1 + X` (exact below `2^52`), `ur = bits(z) + 2^44` gives `e` and the 7-bit index
  `j`, `m = z·2^-e` and `tj = 1 + j/128`; `m - tj` is exact (Sterbenz) and `r` within
  `2·2^-52` of `(m - tj)/tj`, relatively. For `e = j = 0`, `r = x` exactly and the table terms are 0,
  so small `x` needs no branch of its own.
* The tables `IT`, `LH`, `LL`, `L2H`, `L2L` and the coefficients are those of the CellPoly `atanhf`
  ([asinhf.md](asinhf.md#cellpoly); `atanhfW`). Nothing is copied.
* The exceptions are keyed on the whole word, since `log1p` is not odd: a 64-slot perfect hash
  (`Mathri.Asinh.cpExcS`).

**Error.**

* **Tiny path** (`Mathri/Log1p/F32/CR/Tiny.lean`). For `x > 0`,
  `x(1 - 2^-25) < log(1 + x) < x`; for `x < 0`, `|x| < |log(1 + x)| < |x|(1 + 2^-25)`. In each
  case the cell of the 25-bit grid next to `|x|` holds both `|log(1 + x)|` and the exact product,
  so the conversion rounds as `log(1 + x)` does (`lpTiny_pos`, `lpTiny_neg`).
* **Main path**: `K` is within the axiom's margin `3·2^-50·|log(1 + x)|` (`lpKer_ok`,
  `CR/Spec.lean`).

**The axiom** `Mathri.TMD.log1pf_cell : Log1pfCell log1pfCellNear`.

* The statement is in `Mathri/Log1p/F32/CR/Cell.lean`, the list in `CR/TMD.lean`.
* It covers every finite `x > -1` with `|x| ≥ 2^-25`: either `|log(1 + x)|` lies inside a cell
  of the 25-bit grid with a margin of `3·2^-50·|log(1 + x)|`, or `x` is listed by its whole word
  with its cell. 219 inputs are listed.
* [`tools/tmd_log1pf_cell.c`](../tools/tmd_log1pf_cell.c) `3 50` decides it with MPFR: a 64-bit
  filter, then 128-bit directed enclosures. It also stops if `log(1 + x)` is exact or on the grid.
* The axiom is not proved in `MathriTMD`.

**The generator** [`tools/gen_log1pf_cr.py`](../tools/gen_log1pf_cr.py) `near.txt` writes
`CR/TMD.lean` and `CR/Gen.lean`. It evaluates the kernel at each listed input in the six modes, with
MathriIR's evaluator in a temporary Lean file:

* 188 listed inputs whose results lie strictly inside the listed cell are evaluated inputs
  (`log1pfEv`);
* the other 31 are exceptions, each with a binary64 a quarter of the way into its cell (`log1pfE`).

The kernel checks all of it: `cpExcOKS`, `cpEvalOK`, `cpEvalRun` (by `float_decide`), `cpCover` and
`cpHashOK`. `CR/Gen.lean` takes about 90 s, almost all of it in these kernel checks.

### With FMA: `LK` at `1 + x`

With FMA the scalar `mathri_log1pf_cr` runs the kernel `LK` of [logf.md](logf.md#the-fast-path-with-fma), with the table of `logf`, at `v = 1 + x` in binary64 for `|x| ≥ 2^-7`, `-1 < x < ∞`: `v` rounds once, which moves the logarithm by at most `2^-51` (`Mathri/Log/F32/CR/LK/OnePlus.lean`). Where its two ends round apart, and for every other input, it runs the program above as a cold function. Inputs below `2^-7` go there because the bracket `2^-38` is absolute and too wide for a small result. `Mathri.Log1p.F32.CR.LK.Gen.spec` proves it correctly rounded in every mode, under the same axiom.

### `mathri_log1pf_p16`, `mathri_log1pf_p6` (FMA) and their FMA-free variants

`Mathri/Log1p/F32/PnFn.lean`: `logf_pN`'s table-free kernel (`Mathri.Log2.F32.PnFn`) on `1 + x`,
in binary32 arithmetic, with the part of `1 + x` that `RN(1 + x)` loses kept in `f`:

    2^-24 ≤ a < 2^23, x > -1 (one test):
                        u = 1 + x,  kk = (bits(u) + 0xcc8000) >> 23     u ∈ 2^(kk-128)·[0.70, 1.40)
                        s = 2^(128 - kk),  t = s - 1                    s from its word; t exact
                        kc = (kk - 128)·C                               C = RN(log 2)
                        f = fma(x, s, t)                                (1 + x)·2^-k - 1, f ∈ [-0.30, 0.41]
                        fma(f, P(f), kc)                                P: Horner, degree 6 (p6) or 2 (p16)
    otherwise:          mathri_log1pf_p0

* `f` is `RN((1 + x)·s - 1)`; for `k = 0` it is `x` exactly. Without FMA, `x·s` is exact (a power of
  two, no underflow from `2^-24` up) and `f = RN(x·s + t)`, and `RN(RN(f·P) + kc)` ends it.
* Error (`Mathri/Log1p/F32/PnSpec.lean`): for `k = 0`, `logf_pN`'s near-1 case on `f = x`
  (`Mathri.Log2.lp32_zero_real`); otherwise `logf_pN`'s case `k ≠ 0` (`lp32_k_real`) on
  `k·log 2 + log(1 + f)`, which differs from `log(1 + x)` by the rounding of `f`, at most
  `3·2^-24·|log(1 + x)|` (`l1p32_shift`), so `2^-22` relatively in all (`l1p32_finish`).
  The instance's bound (`L1P32Inst.bound`): `1.07·(φ + 2^-21) + 3·2^-21 + 2^-22 ≤ 2^N·2^-24`, with
  `φ` the polynomial's relative error on `[-153/512 - 2^-20, 103/256 + 2^-20]` (`l1p32_red`), and
  covers both variants.
* The polynomials: `tools/synth_log1p_pn32.py` (Remez on that interval, `φ` checked again by
  `interval` in `P6/Data.lean`, `P16/Data.lean`). Base 2 (`2` as its first argument) gives the
  instances for `log2p1f`.
* Without FMA, on the Apple M4, the scalar names `p6` … `p15` run `mathri_log1pf_p0` (`rungAt` in the registry):
  the FMA-free degree-6 Horner chain is about 20% longer in latency than `p0`. Their SPMD versions
  run the FMA-free `p6` program, which is faster in throughput.
* In scalar code, but on the Apple M4, `p6` … `p15` run `mathri_log1pf_p6_h2` (`Mathri.Log1p.F32.P6.GenH2`), the same fast path with `P` by Horner's scheme in `f²`, `g·(g·(g·c6 + (f·c5 + c4)) + (f·c3 + c2)) + (f·c1 + c0)`: one operation more and two dependent steps fewer. Its error is within the bound of the other (`Mathri.Log1p.horn2_spec`, `Mathri/Log1p/F32/PnHorn2.lean`), so the instances are the same. SPMD code keeps Horner's scheme in `f`: the squares of lanes off the fast path can be subnormal, which costs an assist. On the machine of [cr_v](#both-arms-of-the-kernel-cr_v), latency / throughput in TSC cycles: 28.8 / 5.1 before (28.8 / 5.0 for `log2p1f`), 24.8 / 5.2 after, and 36.7 / 7.2 before, 28.3 / 7.0 after without FMA. It was tested on all 2<sup>32</sup> inputs, with FMA and without: at most 22 ulp, and the special values and exception flags of the program before.
* Outside round-to-nearest both run `mathri_log1pf_p0` (`MATHRI_RM_ALT`; `log1pf_p16_any`,
  `log1pf_p6_any`, with `Mathri.Log1p.log1pf_alt`). Without FMA they run `mathri_log1pf_cr`, which
  is faster than the FMA-free `p0` there (`Mathri.Log1p.F32.CrAlt`, on `cr`'s axiom).

### `mathri_log1pf_p0` (FMA) and its FMA-free variant

`Mathri/Log1p/F32/P0/Fn.lean`:

    2^-25 ≤ a, -1 < x < ∞ (one test):  the reduction of _cr, then
                        s = r + r²·((-1/2 + r·C3) + r²·(-1/4))       C3 = RN(1/3)
                        rndB((kd·L2H + LH[j]) + s)
    a < 2^-25:          x
    the ends as in _cr, returning the constants and raising no flags

* With FMA the polynomial and `kd·L2H + LH[j]` are FMAs; the FMA-free variant rounds each product.
* `rndB` is `Mathri.F32.rndBIR`, a binary32 at least as close as RN in any mode.
* The program is faithful in every mode, with no mode switch.
* Error:
  - the main path is within `2^-28·|log(1 + x)|` (`log1pfP0Fma_ok`, `log1pfP0Nf_ok` in
    `P0/Spec.lean`);
  - `x` itself, below `2^-25`, is within an ulp (`tiny_faithful`).

### Both arms of the kernel (`cr_v`)

`LK` at `1 + x` cannot serve `|x| < 2^-7`: its bracket, `2^-38`, is absolute, and too wide for a small result. The scalar `_cr` leaves those inputs to its cold function. In SPMD code a cold call runs lane by lane, and small arguments are what `log1p` is for, so the programs there have a second arm (`Mathri/Log1p/F32/CR/LK/Arms.lean`, for `log1pf`, `log2p1f` and `log10p1f`), with `λ = 1/log b` and `x` exact in binary64:

    2^-7 ≤ |x|, -1 < x < ∞:    k = LK at 1 + x                                 a = k,            b = k + 2^-38
    2^-120 ≤ |x| < 2^-7:       k = x·λ + x²·λ(-1/2 + x/3 - x²/4 + x³/5 - x⁴/6)    a = k - k·2^-41,  b = k + k·2^-41
    rnd(a), if rnd(b) is the same, else the program above, cold

`±0` give `x`, the other inputs the cold function. The polynomial is within `0.6·2^-41` of `λ·log(1 + x)`, relatively (`smKerM_spec`: Taylor's remainder and the roundings, in any rounding mode), so the ends enclose the result, and equal roundings are its rounding (`armShell_isRound`). An arm runs only for a vector with a lane in it.

`mathri_log1pf_cr_v`, `mathri_log2p1f_cr_v` and `mathri_log10p1f_cr_v` (`Mathri.<Func>.F32.CR.GenV`) are correctly rounded in every mode under the axiom of `_cr`. With FMA the SPMD versions of `_cr` run them, and those of `log2p1f_p0` and `log10p1f_p0` too. On the M4 they are faster than the program above in SPMD code (`log1pf_cr_x4`: 63.6 / 6.7 against 72.4 / 7.6), and slower in scalar code (45.5 / 7.2 against 40.3 / 5.5), which keeps it. On a cloud x86 machine (Intel Xeon at 2.3 GHz with AVX-512, clang, `-O3 -march=native`), in TSC cycles, latency / throughput, on the inputs of [timings.md](timings.md) (smaller arguments, which run the polynomial alone, gain more):

| | x4 before | x4 | x8 before | x8 | x16 before | x16 |
|---|---|---|---|---|---|---|
| `log1pf_cr` | 51.7 / 4.77 | 45.8 / 3.39 | 66.8 / 3.16 | 54.9 / 2.17 | 82.3 / 2.92 | 60.8 / 2.15 |
| `log2p1f_cr` | 62.0 / 5.71 | 45.4 / 3.39 | 80.2 / 4.03 | 55.0 / 2.22 | 93.8 / 3.98 | 60.6 / 2.11 |
| `log10p1f_cr` | 69.4 / 7.38 | 45.7 / 3.36 | 95.4 / 4.89 | 55.0 / 2.18 | 111 / 4.52 | 61.0 / 2.14 |

Tested there on all 2<sup>32</sup> inputs in each of the four rounding modes against the scalar `_cr` of before: the x16 versions on every input, the scalar, x4 and x8 ones on a sample, with no difference.

**Without FMA** (`Mathri.<Func>.F32.CR.NoFma`, `Mathri.<Func>.F32.IN.NoFma`) the arms are the same with every FMA a product and a sum: the programs are written in `lpMaM` (`Mathri/Log1p/F32/CR/LK/Ma.lean`), and one proof covers both. The second rounding is nothing against the brackets; the largest is that of `E·(λ·log 2)` in `LK`, up to `2^-42`, where `2^-38` holds the kernel with `3·2^-44` to spare on both sides (`kerM_spec`, `Ker.lean`). Without FMA, but on the Apple M4, the SPMD versions of `log1pf_cr` run them, and `log2p1f_cr`, `log10p1f_cr` and their `p0`, scalar and SPMD (the M4 has `ladderNoFmaM4`); so does `_in` everywhere. On the machine above with `-march=x86-64-v2 -mavx`, on the inputs of [timings.md](timings.md):

| | x1 before | x1 | x4 before | x4 | x8 before | x8 |
|---|---|---|---|---|---|---|
| `log1pf_cr` | 36.7 / 9.9 | as before | 52.0 / 6.93 | 49.1 / 6.08 | 68.4 / 6.48 | 60.5 / 6.18 |
| `log2p1f_cr` | 52.2 / 12.9 | 35.9 / 10.6 | 71.1 / 9.22 | 49.2 / 6.17 | 93.8 / 8.55 | 60.8 / 6.22 |
| `log10p1f_cr` | 41.1 / 12.6 | 35.7 / 10.6 | 76.9 / 12.0 | 48.9 / 6.10 | 109 / 11.8 | 60.7 / 6.19 |
| `log1pf_in` | 45.2 / 15.0 | 40.4 / 13.7 | 68.1 / 8.54 | 61.7 / 7.73 | 90.9 / 8.47 | 80.6 / 8.61 |
| `log2p1f_in` | 66.9 / 23.7 | 40.2 / 13.6 | 87.6 / 12.9 | 54.9 / 6.60 | 112 / 11.9 | 66.8 / 6.66 |
| `log10p1f_in` | 50.5 / 17.9 | 40.1 / 13.6 | 92.2 / 14.4 | 54.4 / 6.72 | 128 / 13.3 | 66.4 / 6.63 |

The scalar `log1pf_cr` stays, no slower than the arms. Tested on all 2<sup>32</sup> inputs against the programs of before: `_cr` in each of the four rounding modes (x8 on every input, the scalar and x4 on a sample), `_in` in round-to-nearest (the scalar and x8; x4 on a sample) and on a sample in the other modes, with no difference.

## Interval version

With FMA, `mathri_log1pf_in` runs the two arms of `mathri_log1pf_cr_v` (above) in round-to-nearest, with the neighbour test for their ends: with `w0` just below half a binary32 unit of `k`, `RN32(k - (w0 - 2^-38))` and `RN32(k + w0)` from `|x| = 2^-7` on, `RN32(k ∓ w0)` below, accepted when they are neighbours (`Mathri.Log1p.F32.IN.Gen.certified`, `armInF_spec` in `Mathri/Log1p/F32/CR/LK/Arms.lean`, with the axiom of `_cr`). Below `2^-25` the test would always fail, `log(1 + x)` being nearer to `x` than to any point between two binary32 numbers: there the ends are the binary32 below `x`, from its word, and `x` (`Mathri.Log1p.tinyNb_spec`, with no axiom). Where the test fails and in the other rounding modes, it calls the program below as a cold function (`Mathri.Log1p.F32.IN.Inst`). Without FMA (`IN.NoFma`) it is the same on the arms without FMA. On x86-64 it was tested on all 2<sup>32</sup> inputs: the scalar and x16 versions, and x4 and x8 on a sample, with no difference from the program below, and the other modes on a sample; the exception flags of the scalar function, on every 31st block of 16 words, are the same but for an underflow at `x = 2^-149`, whose lower end is 0.

`mathri_log1pf_in` returns a strict enclosure `[lo, hi]` of `log(1 + x)` in every rounding mode
(`Log1pSpec32In`; theorem `Mathri.Log1p.lpInFn_spec` in
[`Mathri/Log1p/F32/IN/Spec.lean`](../Mathri/Log1p/F32/IN/Spec.lean), instance in
[`IN/Inst.lean`](../Mathri/Log1p/F32/IN/Inst.lean)), with no axiom beyond that of `mathri_log1pf_cr`
(`Mathri.TMD.log1pf_cell`), no FMA and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It is
the program of `_cr` with the ends of its binary64 in place of the last rounding
(`Mathri/Log1p/F32/IN/Fn.lean`):

    2^-25 ≤ |x|, -1 < x < +∞     ends(±K, or ±z listed for ux)          the kernel of _cr
    x = 2^-149                   [+0, 2^-149]
    0 < |x| < 2^-25 otherwise    ends(x·(1 - 2^-26)) for x > 0, ends(x·(1 + 2^-26)) for x < 0
    ±0, +∞ / -1 / otherwise      [x, x] / [-∞, -∞] / [NaN, NaN]

`ends` is `Mathri.F32.tail2IR`, one comparison and two selects on the binary32 rounding of the
binary64. The kernel and the listed binary64 lie strictly inside the cell of the 25-bit grid that
holds `|log(1 + x)| ≥ 2^-26`, with its sign, by the axiom and the checks of `_cr` (`lp_main_in`, the
interval form of `lp_main`), so they are no binary32 and their ends are those of `log(1 + x)`. Below
2<sup>-25</sup>, `x - x²/2 < log(1 + x) < x`, and the exact product `x·(1 ∓ 2^-26)` lies in the same
cell next to `x` (`lpTinyIn_pos`, `lpTinyIn_neg`); at `x = 2^-149` the cell is `(0, 2^-149)`, which
the program returns from the word (`Mathri.F32.enclX_min_pos` in
[`Mathri/F32/InMin.lean`](../Mathri/F32/InMin.lean)). `log(1 + x)` is never exact on a nonzero
binary32 `x`: no exact case to set apart.

Against `_cr`, that program costs about 15 cycles of latency (73 against 58) and 1.3 of throughput; the x16
version 163 / 8.5 against 147 / 7.7. It is tested by `tools/check_c.py` on every input in the four
modes, with FMA and without: the ends against the directed roundings of MPFR
(`tests/exhaustive32.c`).

## Theorems

* `Mathri.Log1p.F32.CR.Gen.log1pf_spec m : Log1pSpec32RM m (log1pfFn.runM m)`: the rounding of
  `log(1 + x)` in each mode on every finite nonzero `x > -1`, and the ends. It depends on the axiom
  alone (`log1pfCRFn_spec`, `CR/Spec.lean`). `log1pf_cr` gives the family's `.cr` from it
  (`CR/Nearest.lean`).
* `Mathri.Log1p.F32.P0.Inst.log1pf_p0_any m` and `log1pf_p0NoFma_any m`:
  `Log1pSpec32 (….fn.runM m) 0`, with no axiom.
* `Mathri.Log1p.F32.P16.Gen.log1pf_p16`, `log1pf_p16NoFma`, `Mathri.Log1p.F32.P6.Gen.log1pf_p6`,
  `log1pf_p6NoFma`: `Log1pSpec32 fn.run N`, with no axiom; `log1pf_p16_any m` and the like:
  `Log1pSpec32 (fn.runAlt p0.fn m) N`, `p0` outside round-to-nearest (without FMA, `cr`:
  `Mathri.Log1p.F32.CrAlt.log1pf_p6_nf_any` and the like).

## Tests

Run in `~/scratch/c23/log1p`, through the printed C (`Mathri.Emit`).

* All 2^32 inputs in RN, RD, RU and RZ:
  - `_cr` against libm `log1p` in binary64, with MPFR within 2^-46 of the grid;
  - `_p0` against CORE-MATH's `cr_log1pf`, with MPFR on any disagreement.
* The scalar function against the x4, x8 and x16 SPMD versions in every mode.
* Each program built with and without `-DMATHRI_NO_FMA`.
* Flags of `_cr` on every word in the four modes:
  - invalid exactly where a non-NaN input gives NaN;
  - divide-by-zero exactly at `-1`;
  - no overflow;
  - underflow on the nonzero subnormals.

| program | wrong (RN/RD/RU/RZ) | lanes | max error |
|---|---|---|---|
| `log1pf_cr` | 0/0/0/0 | 0 | 0.5 ulp RN, 1 ulp directed |
| `log1pf_p0` (FMA) | 0/0/0/0 | 0 | 1.0 ulp (`tools/check_c.py`, at `0x40104cb2`) |
| `log1pf_p0` (FMA-free) | 0/0/0/0 | 0 | 1.0 ulp (`tools/check_c.py`, at `0x40104cb2`) |
| `log1pf_p16` (FMA) | 0/0/0/0 | 0 | 42196 ulp RN (at `0xbdf0a570`, bound 65536); 1.0 ulp directed (`p0`) |
| `log1pf_p16` (FMA-free) | 0/0/0/0 | 0 | 42196 ulp RN (at `0xbdf0a552`); 1.0 ulp directed |
| `log1pf_p6` (FMA) | 0/0/0/0 | 0 | 20 ulp RN (at `0x3e04170f`, bound 64); 1.0 ulp directed |
| `log1pf_p6` (FMA-free) | 0/0/0/0 | 0 | 20 ulp RN (at `0x3e0403fa`); 1.0 ulp directed |

`log1pf_p16` and `log1pf_p6` were checked with `tools/check_c.py` (all 2^32 inputs in each mode, the
x16 version, the other widths against the scalar on samples).
