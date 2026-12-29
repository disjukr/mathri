# `mathri_erfinv_*` and `mathri_erfinvf_*`: the inverse of `erf`

`erfinv(x) = erf⁻¹(x)` for `|x| < 1` (`Mathri/Special/Erfinv/Spec.lean`): `±0` give `±0`, `±1` give `±∞` (division by zero), `|x| > 1`, `±∞` and NaN give NaN (invalid, but for NaN). No input overflows: `|erf⁻¹ x|` is below 4 on binary32 and below 6 on binary64.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_erfinvf_cr` | correctly rounded, in every rounding mode | `Mathri.Special.Erfinv.F32.CR.Gen.cr`, `certifiedIn` | `Mathri.TMD.erfinvf_cell` |
| `mathri_erfinvf_in` | strict enclosure | `Mathri.Special.Erfinv.F32.CR.Gen.certifiedIn` | `Mathri.TMD.erfinvf_cell` |
| `mathri_erfinvf_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | as `_cr`, whose program they run | as `_cr` |
| the work version `mathri_erfinvf_p0` | within one ulp | `Mathri.Special.Erfinv.F32.P0.Gen.p0` | none |
| `mathri_erfinv_pN`, `N ≥ 2` | within 2<sup>N</sup> ulp | `Mathri.Special.Erfinv.F64.P2.Gen.p2` | none |

The binary64 family has no `_cr` and no `_in`: no search has decided its hard cases. Its names start at `_p2` because no more accurate program is proved. Not timed yet.

`erfcinv` ([erfcinv.md](erfcinv.md)) and `ndtri` ([ndtri.md](ndtri.md)) run the same two kernels.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_erfinv` | (-1, 1) | 170 / 72.5 | 170 / 72.2 | 169 / 72.2 | 170 / 72.2 |
| | All (log-uniform) | 29.2 / 8.8 | 29.2 / 8.8 | 29.2 / 8.8 | 29.2 / 8.8 |
| `mathri_erfinv_p2` | (-1, 1) | 152 / 29.9<br>(151 / 29.8) | 152 / 30.9<br>(152 / 31.0) | 152 / 30.9<br>(152 / 31.0) | 152 / 31.0<br>(152 / 31.0) |
| | All (log-uniform) | 12.6 / 5.2<br>(12.6 / 5.2) | 15.2 / 6.1<br>(15.2 / 6.1) | 15.2 / 6.1<br>(15.2 / 6.1) | 15.1 / 6.1<br>(15.2 / 6.1) |
| `mathri_erfinv_p2_x2` | (-1, 1) | 172 / 33.9<br>(172 / 33.9) | 172 / 33.4<br>(172 / 33.4) | 172 / 33.4<br>(172 / 33.4) | 172 / 33.5<br>(172 / 33.4) |
| | All (log-uniform) | 17.8 / 4.5<br>(17.8 / 4.4) | 20.4 / 4.6<br>(20.4 / 4.6) | 20.4 / 4.6<br>(20.4 / 4.6) | 20.4 / 4.7<br>(20.4 / 4.6) |
| `mathri_erfinv_p2_x4` | (-1, 1) | 222 / 38.5<br>(222 / 38.5) | 240 / 40.3<br>(237 / 39.8) | 241 / 40.4<br>(237 / 39.8) | 242 / 40.3<br>(237 / 39.7) |
| | All (log-uniform) | 50.0 / 5.9<br>(50.0 / 5.9) | 67.0 / 8.4<br>(67.3 / 8.4) | 67.1 / 8.4<br>(67.3 / 8.4) | 67.2 / 8.4<br>(67.4 / 8.4) |
| `mathri_erfinv_p2_x8` | (-1, 1) | 288 / 32.5<br>(287 / 32.2) | 304 / 33.3<br>(302 / 33.2) | 302 / 33.2<br>(303 / 33.2) | 303 / 33.3<br>(303 / 33.2) |
| | All (log-uniform) | 73.0 / 6.0<br>(72.5 / 6.0) | 88.4 / 7.9<br>(88.7 / 7.9) | 88.5 / 7.9<br>(88.9 / 7.9) | 88.6 / 7.9<br>(88.7 / 7.9) |
| pxfm `f_erfinvf` | (-1, 1) | 65.2 / 19.1 | 65.2 / 19.1 | 65.1 / 19.1 | 65.1 / 19.1 |
| | All (log-uniform) | 24.1 / 10.3 | 24.1 / 10.3 | 24.1 / 10.3 | 24.1 / 10.3 |
| `mathri_erfinvf_cr` | (-1, 1) | 162 / 35.5<br>(162 / 35.4) | 270 / 271<br>(271 / 271) | 271 / 272<br>(271 / 271) | 280 / 280<br>(281 / 280) |
| | All (log-uniform) | 124 / 17.4<br>(123 / 17.4) | 239 / 239<br>(239 / 239) | 240 / 240<br>(239 / 239) | 248 / 248<br>(248 / 248) |
| `mathri_erfinvf_cr_x4` | (-1, 1) | 236 / 42.4<br>(235 / 42.4) | 342 / 87.5<br>(342 / 87.7) | 342 / 87.5<br>(344 / 88.0) | 344 / 87.2<br>(343 / 87.2) |
| | All (log-uniform) | 141 / 14.5<br>(141 / 14.5) | 247 / 63.6<br>(247 / 63.8) | 247 / 63.6<br>(247 / 63.5) | 248 / 63.5<br>(248 / 63.4) |
| `mathri_erfinvf_cr_x8` | (-1, 1) | 348 / 36.5<br>(347 / 36.5) | 477 / 59.0<br>(478 / 59.2) | 480 / 59.3<br>(480 / 59.3) | 494 / 60.4<br>(493 / 60.4) |
| | All (log-uniform) | 183 / 13.8<br>(183 / 13.7) | 310 / 37.2<br>(309 / 36.9) | 311 / 37.3<br>(312 / 37.3) | 325 / 38.5<br>(321 / 38.2) |
| `mathri_erfinvf_cr_x16` | (-1, 1) | 548 / 32.2<br>(547 / 32.1) | 688 / 42.5<br>(688 / 42.5) | 693 / 42.5<br>(689 / 42.5) | 697 / 43.1<br>(697 / 43.0) |
| | All (log-uniform) | 267 / 13.5<br>(267 / 13.6) | 410 / 24.9<br>(409 / 24.9) | 411 / 24.9<br>(410 / 24.9) | 418 / 25.5<br>(419 / 25.6) |

## The program

The binary64 program (`Mathri/Special/Erfinv/F64/Fn.lean`) has no FMA and serves both ladders:

    |x| < 1/2:         z = x·x - 1/8,  y = x·(c₀ + z·(c₁ + … + z·c₂₀))
    1/2 ≤ |x| < 1:     u = 1 - |x|                         exact
                       s = -log u                          log_p0 without FMA
                       v = s·2^(2-e) - C                   the product exact
                       y = c₀ + v·(c₁ + … + v·c₁₂),        with the sign of x

In the tail `y = erfc⁻¹(e^(-s))` grows like `√s`, so that a few cells cover every `u` down to `2^-1074`, which `erfcinv` needs: 8 a binade of `s`, 88 from `1/2` to `1024`, a row of 16 words each. The top bits of the word of `s` are the index. `C` is close to the middle of its cell, moved until `erfc⁻¹(e^(-κC))` is all but a binary64: `c₀` then has almost no error of its own.

The binary32 function is the binary64 one between two conversions, so that one rounding matters.

`_p2` is proved in every rounding mode: outside round-to-nearest a copy of it runs in the caller's mode, with no mode set ([`Mathri/Special/Erfinv/F64/AnyMode/Prog.lean`](../Mathri/Special/Erfinv/F64/AnyMode/Prog.lean)).

## Correct rounding (binary32)

`mathri_erfinvf_cr` looks the word of `x` up among the exceptions (a perfect hash) and rounds the binary64 listed there, else that of the binary64 program. `mathri_erfinvf_in` gives the two binary32 around it, and the directed modes of `_cr` take its ends. `Mathri/Special/Erfinv/F32/Cell.lean` proves this for the three functions at once: the binary64 program is within 2<sup>-50</sup> relatively, and the axioms say that, but for the exceptions, no point of the grid of binary32 values and midpoints is that close to the result.

`tools/tmd_erfinvf_cell.c` decides the axioms for every input. MPFR alone would take hours; the tool therefore first runs the binary64 program, whose error is a theorem without an axiom, and lets MPFR decide each input that this puts within 2<sup>-47</sup> of the grid, from the signs of `erf(y) - x` or `erfc(y) - x` at two points 2<sup>-99</sup> apart. So the inputs left out rest on that theorem and on the compiled C of the program, not on MPFR. 5 to 10 s a function on a 4-core cloud x86 machine:

| Function | Inputs | Decided by MPFR | Listed |
|---|---|---|---|
| `erfinvf` | 1065353215 (`0 < x < 1`) | 512 | 8 |
| `erfcinvf` | 1073741822 (`0 < x < 2`, not 1) | 529 | 45 |
| `ndtrif` | 1065353214 (`0 < x < 1`, not 1/2) | 508 | 43 |

`tools/gen_erfinvf_cr.py` writes the axioms and the exceptions from its output.

## The proof

Nothing here needs a bound of `erf⁻¹` itself: `erf⁻¹` is the solution of a differential equation (`Mathri/Special/Erfinv/Ode.lean`). For a polynomial `p` for `erfc⁻¹(e^(-κ(C + v)))` on `|v| ≤ r` put

    W(v) = 2/(κ√π) · p'(v) · e^(κ(C + v) - p(v)²),        W' = W · D/p',   D = p'' + κp' - 2pp'²

`W = 1` for the exact solution. `D` is a polynomial with rational coefficients, whose size on the cell a sum of absolute values bounds: `W` stays near its value at one point. And `erfc(p(v)) - e^(-κ(C + v))` has the derivative `κe^(-κ(C + v))·(1 - W)`; integrated from the right end of the cell, where it is known, its relative error does not grow, however wide the cell. So a cell needs two numbers at one point, `erfcx(p(r))` and `e^(κ(C + r) - p(r)²)`, from the enclosures of `Mathri.Real.erfcxChk` and FloatLib. FloatLib's Lipschitz bound of `erf⁻¹` turns the error of `erfc(p(v))` into one of `p(v)`. The center is the case `κ = 0`, from the value at 0.

These polynomials (degree 20, coefficients of 110 bits; the center has 44 odd terms) are within 2<sup>-59</sup>; they are only in the certificates. `Mathri/Special/Erfinv/F64/Kernel.lean` compares the program's words with them coefficient by coefficient and adds the roundings and the logarithm's ulp: 3.4 · 2<sup>-53</sup> relatively in the center, 3.95 · 2<sup>-53</sup> in the tail, hence 4 ulp.

`tools/gen_erfinv.py` writes `Mathri/Special/Erfinv/F64/Data.lean` and the certificates `Mathri/Special/Erfinv/F64/Cert/*.lean`, about 20 s each for the kernel.

## Tests

`tests/ext_erfinv.c` compares every name, scalar and SPMD, in the four rounding modes with Newton's method on MPFR's `erf` and `erfc` (`tests/ext_erfinv.h`), on random inputs, at the cuts of the domain, at every input the axioms list and on the special inputs.
