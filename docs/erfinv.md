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
| `mathri_erfinv_p2` | (-1, 1) | 155 / 33.1<br>(155 / 33.5) | 233 / 235<br>(232 / 235) | 232 / 235<br>(233 / 235) | 233 / 235<br>(233 / 235) |
| | All (log-uniform) | 116 / 15.7<br>(116 / 15.7) | 198 / 202<br>(198 / 202) | 198 / 202<br>(199 / 203) | 199 / 202<br>(198 / 202) |
| `mathri_erfinv_p2_x2` | (-1, 1) | 188 / 40.0<br>(187 / 39.9) | 270 / 137<br>(271 / 137) | 270 / 137<br>(269 / 137) | 270 / 137<br>(270 / 137) |
| | All (log-uniform) | 118 / 10.9<br>(118 / 10.8) | 203 / 103<br>(203 / 104) | 203 / 104<br>(203 / 104) | 203 / 104<br>(203 / 104) |
| `mathri_erfinv_p2_x4` | (-1, 1) | 252 / 44.0<br>(252 / 44.0) | 345 / 84.0<br>(345 / 84.0) | 344 / 84.1<br>(345 / 84.0) | 345 / 84.1<br>(345 / 84.0) |
| | All (log-uniform) | 143 / 12.5<br>(143 / 12.5) | 238 / 57.7<br>(238 / 58.6) | 238 / 58.4<br>(238 / 58.5) | 238 / 58.5<br>(238 / 58.6) |
| `mathri_erfinv_p2_x8` | (-1, 1) | 370 / 39.6<br>(370 / 39.7) | 463 / 57.1<br>(465 / 57.3) | 465 / 57.3<br>(464 / 57.4) | 464 / 57.4<br>(466 / 57.3) |
| | All (log-uniform) | 157 / 10.2<br>(157 / 10.2) | 254 / 30.8<br>(255 / 30.9) | 254 / 30.9<br>(255 / 30.9) | 254 / 30.9<br>(255 / 30.8) |
| pxfm `f_erfinvf` | (-1, 1) | 65.2 / 19.1 | 65.2 / 19.1 | 65.1 / 19.1 | 65.1 / 19.1 |
| | All (log-uniform) | 24.1 / 10.3 | 24.1 / 10.3 | 24.1 / 10.3 | 24.1 / 10.3 |
| `mathri_erfinvf_cr` | (-1, 1) | 163 / 37.1<br>(162 / 37.0) | 270 / 271<br>(269 / 270) | 271 / 271<br>(271 / 271) | 280 / 280<br>(280 / 280) |
| | All (log-uniform) | 124 / 17.4<br>(124 / 17.4) | 239 / 239<br>(239 / 239) | 240 / 240<br>(240 / 240) | 248 / 249<br>(248 / 248) |
| `mathri_erfinvf_cr_x4` | (-1, 1) | 254 / 45.1<br>(254 / 45.1) | 361 / 91.6<br>(360 / 91.4) | 360 / 91.7<br>(360 / 91.6) | 362 / 91.8<br>(362 / 91.4) |
| | All (log-uniform) | 142 / 14.6<br>(142 / 14.6) | 246 / 63.5<br>(247 / 63.6) | 246 / 63.5<br>(246 / 63.6) | 247 / 63.4<br>(248 / 63.8) |
| `mathri_erfinvf_cr_x8` | (-1, 1) | 390 / 41.3<br>(389 / 41.1) | 511 / 63.2<br>(514 / 63.0) | 513 / 63.5<br>(516 / 63.3) | 523 / 64.7<br>(526 / 64.3) |
| | All (log-uniform) | 186 / 14.1<br>(186 / 14.1) | 309 / 37.3<br>(313 / 37.6) | 310 / 37.5<br>(313 / 37.7) | 321 / 38.8<br>(322 / 39.1) |
| `mathri_erfinvf_cr_x16` | (-1, 1) | 634 / 37.8<br>(632 / 38.0) | 777 / 47.7<br>(779 / 47.8) | 778 / 48.0<br>(780 / 47.9) | 786 / 48.4<br>(786 / 48.5) |
| | All (log-uniform) | 277 / 14.3<br>(277 / 14.3) | 419 / 25.4<br>(420 / 25.5) | 420 / 25.6<br>(421 / 25.6) | 428 / 26.2<br>(428 / 26.2) |

## The program

The binary64 program (`Mathri/Special/Erfinv/F64/Fn.lean`) has no FMA and serves both ladders:

    |x| < 1/2:         z = x·x - 1/8,  y = x·(c₀ + z·(c₁ + … + z·c₂₀))
    1/2 ≤ |x| < 1:     u = 1 - |x|                         exact
                       s = -log u                          log_p0 without FMA
                       v = s·2^(2-e) - C                   the product exact
                       y = c₀ + v·(c₁ + … + v·c₁₂),        with the sign of x

In the tail `y = erfc⁻¹(e^(-s))` grows like `√s`, so that a few cells cover every `u` down to `2^-1074`, which `erfcinv` needs: 8 a binade of `s`, 88 from `1/2` to `1024`, a row of 16 words each. The top bits of the word of `s` are the index. `C` is close to the middle of its cell, moved until `erfc⁻¹(e^(-κC))` is all but a binary64: `c₀` then has almost no error of its own.

The binary32 function is the binary64 one between two conversions, so that one rounding matters.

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
