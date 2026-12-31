# `mathri_gamma_p[f]_*` and `mathri_gamma_q[f]_*`: the regularized incomplete gamma functions

`P(a, x) = (∫₀ˣ t^(a-1)·e^-t dt)/Γ(a)` and `Q(a, x) = 1 - P(a, x)`, for finite positive `a` and `x`; `a` comes first, as in Boost
(`gamma_p`, `gamma_q`) and SciPy (`gammainc`, `gammaincc`). Each is accurate relatively where it is small, which `1` minus the other is
not. At the ends the limits:

| | `P` | `Q` |
|---|---|---|
| `x = ±0`, `a > 0` or `+∞` | `+0` | `1` |
| `a = +∞`, `x` finite | `+0` | `1` |
| `x = +∞`, `a` finite | `1` | `+0` |
| `a = ±0`, `x > 0` or `+∞` | `1` | `+0` |

Both arguments zero, both `+∞`, a negative argument, `-∞` and NaN give NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_gamma_inc_P` | (0, π/2]² | 890 / 750 | 1147 / 1007 | 912 / 772 | 884 / 745 |
| | All (log-uniform) | 448 / 344 | 452 / 309 | 444 / 308 | 452 / 310 |
| Cephes `igamf` | (0, π/2]² | 254 / 212 | 254 / 213 | 254 / 213 | 254 / 213 |
| | All (log-uniform) | 115 / 86.1 | 116 / 87.5 | 115 / 87.2 | 116 / 87.5 |
| pxfm `f_gamma_pf` | (0, π/2]² | 252 / 210 | 252 / 210 | 252 / 210 | 252 / 211 |
| | All (log-uniform) | 80.1 / 61.4 | 80.0 / 61.3 | 80.0 / 61.4 | 80.1 / 61.3 |
| `mathri_gamma_pf_p0` | (0, π/2]² | 182 / 108<br>(183 / 108) | 274 / 274<br>(272 / 273) | 275 / 274<br>(272 / 273) | 274 / 274<br>(272 / 273) |
| | All (log-uniform) | 106 / 83.9<br>(106 / 83.8) | 228 / 228<br>(230 / 227) | 228 / 228<br>(230 / 228) | 228 / 228<br>(231 / 229) |
| `mathri_gamma_pf_p0_x4` | (0, π/2]² | 317 / 69.2<br>(318 / 69.2) | 409 / 102<br>(410 / 103) | 409 / 102<br>(410 / 102) | 410 / 103<br>(411 / 103) |
| | All (log-uniform) | 287 / 64.3<br>(286 / 64.4) | 379 / 94.9<br>(380 / 94.7) | 379 / 95.0<br>(380 / 95.0) | 379 / 94.8<br>(380 / 94.9) |
| `mathri_gamma_pf_p0_x8` | (0, π/2]² | 514 / 58.7<br>(514 / 58.8) | 609 / 74.9<br>(609 / 74.8) | 609 / 74.9<br>(609 / 74.9) | 609 / 74.9<br>(609 / 74.8) |
| | All (log-uniform) | 509 / 58.6<br>(509 / 58.6) | 606 / 74.8<br>(605 / 74.7) | 606 / 74.7<br>(605 / 74.6) | 607 / 74.6<br>(605 / 74.6) |
| `mathri_gamma_pf_p0_x16` | (0, π/2]² | 1100 / 67.9<br>(1098 / 68.0) | 1221 / 75.8<br>(1216 / 75.6) | 1220 / 75.9<br>(1215 / 75.6) | 1216 / 75.7<br>(1216 / 75.7) |
| | All (log-uniform) | 1149 / 70.9<br>(1149 / 71.0) | 1269 / 78.9<br>(1266 / 78.8) | 1270 / 78.8<br>(1266 / 78.7) | 1268 / 78.9<br>(1265 / 78.8) |
| GSL `gsl_sf_gamma_inc_Q` | (0, π/2]² | 1618 / 1449 | 7224 / 7062 | 2930 / 2762 | 1606 / 1436 |
| | All (log-uniform) | 440 / 343 | 578 / 441 | 436 / 305 | 443 / 308 |
| Cephes `igamcf` | (0, π/2]² | 257 / 213 | 257 / 213 | 257 / 214 | 257 / 213 |
| | All (log-uniform) | 116 / 87.1 | 117 / 88.1 | 116 / 87.7 | 117 / 88.0 |
| pxfm `f_gamma_qf` | (0, π/2]² | 255 / 210 | 255 / 210 | 255 / 210 | 255 / 210 |
| | All (log-uniform) | 76.8 / 54.0 | 76.8 / 54.0 | 76.8 / 54.1 | 76.8 / 54.2 |
| `mathri_gamma_qf_p0` | (0, π/2]² | 251 / 122<br>(252 / 123) | 346 / 348<br>(347 / 348) | 346 / 348<br>(347 / 349) | 346 / 348<br>(346 / 349) |
| | All (log-uniform) | 125 / 83.9<br>(125 / 84.0) | 253 / 253<br>(253 / 253) | 253 / 253<br>(253 / 253) | 253 / 253<br>(253 / 253) |
| `mathri_gamma_qf_p0_x4` | (0, π/2]² | 553 / 132<br>(549 / 132) | 655 / 164<br>(653 / 164) | 654 / 165<br>(653 / 164) | 654 / 165<br>(653 / 164) |
| | All (log-uniform) | 392 / 96.5<br>(391 / 96.4) | 498 / 125<br>(497 / 124) | 499 / 125<br>(497 / 124) | 499 / 125<br>(498 / 124) |
| `mathri_gamma_qf_p0_x8` | (0, π/2]² | 931 / 110<br>(935 / 111) | 1027 / 127<br>(1031 / 128) | 1028 / 127<br>(1032 / 128) | 1027 / 127<br>(1031 / 128) |
| | All (log-uniform) | 680 / 82.4<br>(679 / 82.6) | 802 / 99.3<br>(803 / 99.4) | 803 / 99.2<br>(803 / 99.4) | 803 / 99.3<br>(804 / 99.3) |
| `mathri_gamma_qf_p0_x16` | (0, π/2]² | 1935 / 120<br>(1923 / 119) | 2052 / 128<br>(2046 / 127) | 2052 / 128<br>(2044 / 127) | 2052 / 128<br>(2044 / 127) |
| | All (log-uniform) | 1419 / 88.8<br>(1413 / 88.3) | 1573 / 97.7<br>(1558 / 96.7) | 1575 / 97.6<br>(1559 / 96.8) | 1576 / 97.3<br>(1559 / 96.7) |
| GSL `gsl_sf_gamma_inc_P` | (0, π/2]² | 885 / 748 | 1137 / 1001 | 903 / 768 | 878 / 743 |
| | All (log-uniform) | 413 / 306 | 456 / 296 | 482 / 310 | 459 / 302 |
| Cephes `igam` | (0, π/2]² | 458 / 446 | 458 / 446 | 458 / 445 | 459 / 447 |
| | All (log-uniform) | 148 / 124 | 144 / 120 | 147 / 125 | 145 / 122 |
| pxfm `f_gamma_p` | (0, π/2]² | 607 / 563 | 606 / 563 | 606 / 563 | 606 / 564 |
| | All (log-uniform) | 130 / 104 | 130 / 103 | 130 / 104 | 130 / 104 |
| `mathri_gamma_p_p3` | (0, π/2]² | 211 / 151<br>(317 / 258) | 307 / 310<br>(419 / 420) | 306 / 309<br>(418 / 420) | 306 / 308<br>(418 / 420) |
| | All (log-uniform) | 116 / 97.8<br>(148 / 127) | 228 / 226<br>(258 / 258) | 226 / 226<br>(258 / 258) | 226 / 226<br>(258 / 258) |
| `mathri_gamma_p_p3_x2` | (0, π/2]² | 871 / 400<br>(952 / 443) | 966 / 484<br>(1036 / 521) | 961 / 482<br>(1036 / 521) | 963 / 483<br>(1036 / 520) |
| | All (log-uniform) | 257 / 116<br>(318 / 145) | 373 / 187<br>(429 / 215) | 369 / 185<br>(428 / 215) | 368 / 185<br>(428 / 215) |
| `mathri_gamma_p_p3_x4` | (0, π/2]² | 2187 / 533<br>(2240 / 545) | 2288 / 570<br>(2345 / 584) | 2282 / 569<br>(2341 / 583) | 2286 / 569<br>(2342 / 583) |
| | All (log-uniform) | 594 / 140<br>(723 / 172) | 713 / 176<br>(845 / 209) | 712 / 176<br>(845 / 208) | 711 / 175<br>(845 / 208) |
| `mathri_gamma_p_p3_x8` | (0, π/2]² | 5577 / 695<br>(5845 / 729) | 5716 / 714<br>(5980 / 747) | 5716 / 712<br>(5966 / 745) | 5707 / 712<br>(5971 / 745) |
| | All (log-uniform) | 1453 / 181<br>(1776 / 220) | 1597 / 199<br>(1920 / 239) | 1598 / 199<br>(1916 / 239) | 1593 / 199<br>(1918 / 239) |
| GSL `gsl_sf_gamma_inc_Q` | (0, π/2]² | 1612 / 1445 | 7278 / 7119 | 2880 / 2714 | 1599 / 1433 |
| | All (log-uniform) | 396 / 293 | 457 / 300 | 466 / 295 | 443 / 288 |
| Cephes `igamc` | (0, π/2]² | 458 / 446 | 461 / 448 | 463 / 451 | 461 / 449 |
| | All (log-uniform) | 148 / 124 | 145 / 120 | 147 / 124 | 145 / 122 |
| pxfm `f_gamma_q` | (0, π/2]² | 614 / 562 | 614 / 562 | 613 / 562 | 614 / 563 |
| | All (log-uniform) | 117 / 84.7 | 117 / 84.8 | 117 / 84.6 | 117 / 85.1 |
| `mathri_gamma_q_p3` | (0, π/2]² | 208 / 163<br>(315 / 265) | 308 / 309<br>(418 / 420) | 307 / 309<br>(417 / 419) | 306 / 308<br>(417 / 419) |
| | All (log-uniform) | 123 / 100<br>(157 / 130) | 227 / 225<br>(257 / 257) | 226 / 225<br>(257 / 257) | 225 / 225<br>(257 / 257) |
| `mathri_gamma_q_p3_x2` | (0, π/2]² | 873 / 409<br>(954 / 452) | 971 / 486<br>(1041 / 523) | 967 / 484<br>(1042 / 522) | 965 / 484<br>(1041 / 522) |
| | All (log-uniform) | 269 / 118<br>(331 / 148) | 373 / 187<br>(428 / 215) | 369 / 185<br>(428 / 214) | 368 / 184<br>(428 / 215) |
| `mathri_gamma_q_p3_x4` | (0, π/2]² | 2200 / 537<br>(2255 / 552) | 2296 / 573<br>(2357 / 588) | 2294 / 571<br>(2356 / 587) | 2297 / 572<br>(2358 / 587) |
| | All (log-uniform) | 614 / 144<br>(747 / 175) | 723 / 179<br>(853 / 211) | 723 / 178<br>(852 / 211) | 721 / 178<br>(855 / 211) |
| `mathri_gamma_q_p3_x8` | (0, π/2]² | 5628 / 700<br>(5889 / 735) | 5763 / 720<br>(6029 / 752) | 5748 / 718<br>(6029 / 751) | 5749 / 719<br>(6025 / 751) |
| | All (log-uniform) | 1496 / 185<br>(1815 / 225) | 1627 / 203<br>(1944 / 242) | 1623 / 202<br>(1943 / 241) | 1626 / 202<br>(1944 / 241) |

| | promise | domain |
|---|---|---|
| `gamma_pf`, `gamma_qf` | `_p0`: within an ulp | all of binary32 |
| `gamma_p`, `gamma_q` | `_p3`: within 8 ulp | all of binary64, subnormal arguments and results included |

There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made.

## The binary32 programs

`mathri_gamma_pf_p0` and `mathri_gamma_qf_p0` (`Mathri/Special/GammaInc/F32/Fn.lean`) are within an ulp for all finite positive binary32
`a` and `x`, subnormal results included, with no axiom (`Mathri.Special.GammaInc.F32.fn_spec`). Both compute in binary64 the one of `P`
and `Q` that is the smaller or not much larger, and round it, or `1` minus it. With `D = x^a·e^-x/Γ(a+1)`:

    a ≥ 8, a/2 ≤ x ≤ 2a     Temme's form
    Q, a < 1, x < 4         -(t + (1 + t)·g), t = expm1(a·(log x - log Γ(a+1)/a)), g = a·∑_{k≥1} (-x)^k/(k!·(a+k))
    otherwise
      x < max(4, a)         P = D·(1 + x/(a+1) + x²/((a+1)(a+2)) + …), 29 terms
      x ≥ max(4, a)         Q = D·a·(1/(x+1-a - 1·(1-a)/(x+3-a - 2·(2-a)/(x+5-a - …)))), 12 terms

* The regions are chosen by one comparison each. What is cheap in both arms is a select: `a < 8` in `D`, the side of the mean in Temme's
  form, `P` or `1 - P`.
* `D = e^-E·H/(√(2πz)·G(z))` with a polynomial in `1/z` for Stirling's `1/G`. For `a ≥ 8`, `z = a`, `E = x - a - a·log(x/a)` and `H = 1`;
  for `a < 8`, `z = a + 16`, `E = z·log z - 16 + (x - a - a·log x)` and `H = (a+1)(a+2)…(a+16)`. For `E > 150` the results are `0` and `1`:
  the smaller of `P` and `Q` is far below half the least subnormal number.
* The series is summed in two halves that do not wait for each other, with one division (`Mathri/Special/GammaInc/Halves.lean`).
* `exp`, `expm1` and `log` are the bodies of the `_p0` programs of binary64 (with FMA, or their FMA-free variants).
* Around `x = a` the difference in `E` would cancel. With `w = (x-a)/(x+a)`, `log(x/a) = 2w + 2w³·A(w²)`, so that
  `E = w·((x-a) - 2a·w²·A(w²))`, where little cancels.
* Temme's form is `e^-E·(erfcx(√E)/2 ± S(1/a, w)/√(2πa))`, `+` for `Q` at `x ≥ a` and `-` for `P` at `x < a`. `S` is a polynomial of
  degree 6 in `1/a`, whose coefficients are polynomials of degree 17 to 2 in `w`, the Taylor polynomials at `w = 0`
  (`tools/gen_gammainc.py`). This is one formula for every `a ≥ 8`, up to the largest binary32. `erfcx(z)` is `p(t)/(1 + 2z)`,
  `t = (z-3)/(z+3)`, with one polynomial of degree 17 for all `z ≥ 0`.

With FMA and without, the programs are the same but for the functions they call.

## The binary64 programs

`mathri_gamma_p_p3` and `mathri_gamma_q_p3` (`Mathri/Special/GammaInc/F64/Fn.lean`) are one text, with FMA or without, and share one
function out of line, which computes the smaller of `P` and `Q`, or the one nearer to it, and gives it or `1` minus it. With
`A = max(a, 1)`:

    E > 745                      0 and 1
    a ≥ 1, x ≤ 4a, and           Temme's form, e^-E·(erfcx(√E)/2 ± S/√a)
      x ≥ a/2 (a/4 for a ≥ 16)
    otherwise, x > A             Q = e^-E·C·√a/x, for a < 1 e^-E·C·a/x
               x ≤ A             P = e^-E·F/√a, for a < 1 e^-E·(1 + a·H)

* `E = x - a - a·log(x/a)` is a pair; for `a < 1` it is `x - a·log x` for `x > 1` and `-a·log x` for `x ≤ 1`. The logarithm of
  `x·2^-k/A` comes from a table of 64 cells of its own, and the part of `E` that `2^k` gives is added as a pair, so that `E` keeps its
  relative accuracy near `x = a`, where it is `0`.
* `S`, `C`, `F` and `H` are polynomials in two variables, a function of `1/a` (of `a`, for `a < 1`) and a quotient of `x` and `a`. A row
  of coefficients serves one interval of `a`: `[0, 1]`, `[1, 2]`, `[2, 4]`, `[4, 8]`, `[8, 16]` and all from 16 on. There is no loop. The first
  terms are added as pairs, and so is the product with the factor in front.
* `erfcx(√E)/2` is a polynomial in `1/(3 + √E)`, one of 8 rows.
* For `a < 1`, `x ≤ 1` and `E < 1`, `Q = -(expm1(-E) + e^-E·a·H)`, with `1 - e^-E` from its series for `E < 2^-8`: `1 - P` would lose the
  accuracy of a small `Q`.
* The exponential is the kernel of `exp`. Its product with the factor is computed `2^200` times too large and scaled back by one
  multiplication, which rounds only where the result is subnormal.
* The rows are chosen by the exponent of `a`, the parts by two comparisons. What is cheap in both arms is a select.
* Arguments outside `[2^-460, 2^498]` go through a function out of line, which scales them or gives the limit.

The programs have 28 KB of tables of their own and share those of the exponential with `exp`.

## The proof of the binary32 programs

* **Temme's form** (`temme_right`, `temme_left` in `Mathri/Special/GammaInc/F32/Temme.lean`) is within `2^-28` relatively of `Q` and `P`
  for every real `a ≥ 8` and `a/2 ≤ x ≤ 2a`. Nothing is taken from the theory of uniform expansions. Both sides are differentiated in `x`:
  the derivative of `P` is the density `x^(a-1)·e^-x/Γ(a)`, that of the form is the density times an expression in `1/a` and `λ = x/a`, and
  a monotonicity argument turns a relative bound between the derivatives into one between the functions
  (`Mathri/Special/GammaInc/Cmp.lean`). The bound is checked by exact rational arithmetic on 10 pieces of `λ`, for all `1/a` in
  `[0, 1/8]` at once (`F32/Piece/`, generated). In the tails, to `λ = 10` and to `λ = 5/1024`, other polynomials that only the proof uses
  carry the comparison on, to where the density is negligible against what is claimed.
* **The series and the fraction** are compared with `P` and `Q` in the same way: a cut series times `x·density/a` has a derivative that
  differs from the density by a single term (`ser_near`, `frac_near`). For the fraction what is left is `c₁₂/B₁₂²`, with polynomials
  `c₁₂` and `B₁₂` in `a` and `x`, bounded on pieces of `a ≤ 8`, and by the signs of the coefficients at `x = 2a` for every `a ≥ 8`.
* **`erfcx`** (`near_erfcx` in `Mathri/Special/GammaInc/Ecx.lean`): a function that solves `y' = 2z·y - 2/√π` but for a small residual, and
  is bounded, is as near to `erfcx`. For `p(t)/(1 + 2z)` the residual is a polynomial in `t` over a known factor, bounded on 32 pieces.
* **`D` for `a < 8`** follows from the case `z ≥ 16` by `Γ(z+1) = (a+1)…(a+16)·Γ(a+1)` (`xdens_shift`).
* **Rounding**: every step has a relative bound counted in units of `2^-52` (`Rel.lean`, `Rt.lean`). The value before the last rounding
  is within `2^-26` relatively, and that rounding gives one of the two neighbours. Before a subtraction from `1`
  the error of `P` or `Q` is below `2^-36` where the difference can be as small as `1/512`, so that the bound holds after it too.

## The proof of the binary64 programs

There is no axiom (`pqF_spec` in `Mathri/Special/GammaInc/F64/Ends.lean`).

* **The exact side.** The functions that `S`, `C`, `F` and `H` stand for solve linear differential equations in `x` for a fixed `a`. For
  each interval of `a` there are certificate polynomials with integer coefficients, longer than those of the program. What is left when
  they are put into the equation is again a polynomial, whose coefficients in a Chebyshev basis bound it on the whole interval at once.
  From this follows, as for binary32, how near they are to the functions. The value at one point of `x` that this needs, and the join
  between two intervals of `a`, are certificates of the same kind. The last interval, `1/a` in `[0, 1/16]`, covers every `a ≥ 16`.
* **The program's polynomials** are expanded exactly from their operations, with the coefficients as they are in the tables, and compared
  with the certificate polynomials coefficient by coefficient (`…_poly`). A bound of the rounding errors is computed operation by operation
  in integer arithmetic (`…_rnd…`), once with FMA and once without.
* All of this is checked by the kernel (`decide +kernel`) in the modules `F64/Cert`, written by `tools/gen_gammainc64.py`. They take
  some minutes to build.
* **The result.** The relative errors of the factors are added and counted in ulps. The promise is what this sum gives, rounded up
  to a power of two, for either function on the whole range: the tests find errors far below it.

## Tests

`tests/ext_gammainc.c` compares with MPFR in the four rounding modes, on random pairs of every magnitude, on each region of the program
and within a few `√a` of `x = a` for every `a` up to the largest. The reference is the power series, and from `a = 10^5` on the integral
itself by the tanh-sinh rule; the test compares the two with each other first. The SPMD versions of 4, 8 and 16 lanes are compared with
the scalar one bit for bit.

For binary64 the same file tests random pairs of every magnitude, `x = a` and its neighbours, `a < 1` with `Q` down to its underflow, the bounds of the
rows and of the parts, `a` up to the largest finite number, subnormal arguments, and the ends.
