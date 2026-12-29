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
| `mathri_gamma_pf_p0` | (0, π/2]² | 184 / 109<br>(184 / 108) | 278 / 279<br>(274 / 274) | 278 / 280<br>(274 / 274) | 277 / 279<br>(274 / 273) |
| | All (log-uniform) | 106 / 84.0<br>(107 / 84.1) | 230 / 231<br>(229 / 230) | 230 / 231<br>(229 / 230) | 230 / 231<br>(229 / 230) |
| `mathri_gamma_pf_p0_x4` | (0, π/2]² | 325 / 70.5<br>(326 / 70.2) | 412 / 103<br>(413 / 103) | 412 / 103<br>(412 / 103) | 411 / 103<br>(412 / 103) |
| | All (log-uniform) | 292 / 64.9<br>(290 / 65.2) | 382 / 95.4<br>(382 / 95.6) | 382 / 95.1<br>(382 / 95.5) | 381 / 95.2<br>(382 / 95.8) |
| `mathri_gamma_pf_p0_x8` | (0, π/2]² | 525 / 60.4<br>(524 / 60.2) | 623 / 76.5<br>(620 / 76.4) | 622 / 76.6<br>(619 / 76.5) | 622 / 76.7<br>(620 / 76.4) |
| | All (log-uniform) | 521 / 60.1<br>(518 / 60.1) | 618 / 76.0<br>(615 / 75.8) | 617 / 76.0<br>(615 / 75.8) | 618 / 76.0<br>(614 / 75.9) |
| `mathri_gamma_pf_p0_x16` | (0, π/2]² | 1127 / 70.0<br>(1131 / 70.0) | 1241 / 77.2<br>(1243 / 77.3) | 1240 / 77.2<br>(1247 / 77.5) | 1238 / 77.2<br>(1245 / 77.5) |
| | All (log-uniform) | 1186 / 73.9<br>(1188 / 73.8) | 1300 / 80.8<br>(1308 / 81.3) | 1303 / 81.0<br>(1307 / 81.2) | 1301 / 80.7<br>(1306 / 81.4) |
| GSL `gsl_sf_gamma_inc_Q` | (0, π/2]² | 1618 / 1449 | 7224 / 7062 | 2930 / 2762 | 1606 / 1436 |
| | All (log-uniform) | 440 / 343 | 578 / 441 | 436 / 305 | 443 / 308 |
| Cephes `igamcf` | (0, π/2]² | 257 / 213 | 257 / 213 | 257 / 214 | 257 / 213 |
| | All (log-uniform) | 116 / 87.1 | 117 / 88.1 | 116 / 87.7 | 117 / 88.0 |
| pxfm `f_gamma_qf` | (0, π/2]² | 255 / 210 | 255 / 210 | 255 / 210 | 255 / 210 |
| | All (log-uniform) | 76.8 / 54.0 | 76.8 / 54.0 | 76.8 / 54.1 | 76.8 / 54.2 |
| `mathri_gamma_qf_p0` | (0, π/2]² | 251 / 122<br>(252 / 122) | 345 / 348<br>(346 / 348) | 346 / 348<br>(346 / 348) | 345 / 348<br>(346 / 348) |
| | All (log-uniform) | 126 / 84.0<br>(126 / 83.8) | 254 / 255<br>(253 / 254) | 254 / 254<br>(253 / 254) | 253 / 254<br>(252 / 254) |
| `mathri_gamma_qf_p0_x4` | (0, π/2]² | 578 / 139<br>(582 / 139) | 673 / 169<br>(675 / 169) | 673 / 169<br>(675 / 169) | 673 / 168<br>(675 / 169) |
| | All (log-uniform) | 405 / 99.7<br>(406 / 99.6) | 517 / 129<br>(517 / 129) | 517 / 128<br>(517 / 129) | 516 / 128<br>(518 / 129) |
| `mathri_gamma_qf_p0_x8` | (0, π/2]² | 970 / 117<br>(981 / 118) | 1076 / 134<br>(1087 / 135) | 1076 / 133<br>(1087 / 135) | 1076 / 133<br>(1087 / 135) |
| | All (log-uniform) | 704 / 86.2<br>(704 / 86.1) | 828 / 103<br>(829 / 102) | 828 / 102<br>(828 / 103) | 828 / 103<br>(829 / 103) |
| `mathri_gamma_qf_p0_x16` | (0, π/2]² | 1963 / 122<br>(1970 / 123) | 2088 / 130<br>(2091 / 130) | 2088 / 130<br>(2089 / 130) | 2088 / 130<br>(2083 / 130) |
| | All (log-uniform) | 1485 / 92.7<br>(1485 / 92.8) | 1621 / 100<br>(1620 / 101) | 1621 / 100<br>(1622 / 100) | 1621 / 101<br>(1623 / 101) |
| GSL `gsl_sf_gamma_inc_P` | (0, π/2]² | 885 / 748 | 1137 / 1001 | 903 / 768 | 878 / 743 |
| | All (log-uniform) | 413 / 306 | 456 / 296 | 482 / 310 | 459 / 302 |
| Cephes `igam` | (0, π/2]² | 458 / 446 | 458 / 446 | 458 / 445 | 459 / 447 |
| | All (log-uniform) | 148 / 124 | 144 / 120 | 147 / 125 | 145 / 122 |
| pxfm `f_gamma_p` | (0, π/2]² | 607 / 563 | 606 / 563 | 606 / 563 | 606 / 564 |
| | All (log-uniform) | 130 / 104 | 130 / 103 | 130 / 104 | 130 / 104 |
| `mathri_gamma_p_p3` | (0, π/2]² | 211 / 154<br>(318 / 258) | 310 / 313<br>(419 / 422) | 312 / 314<br>(417 / 420) | 310 / 312<br>(416 / 421) |
| | All (log-uniform) | 117 / 102<br>(149 / 131) | 225 / 225<br>(258 / 258) | 227 / 227<br>(257 / 257) | 225 / 226<br>(257 / 257) |
| `mathri_gamma_p_p3_x2` | (0, π/2]² | 871 / 401<br>(933 / 433) | 960 / 482<br>(1028 / 515) | 964 / 482<br>(1026 / 515) | 961 / 481<br>(1025 / 514) |
| | All (log-uniform) | 257 / 117<br>(316 / 145) | 368 / 184<br>(429 / 212) | 371 / 184<br>(425 / 212) | 368 / 184<br>(426 / 212) |
| `mathri_gamma_p_p3_x4` | (0, π/2]² | 2225 / 541<br>(2238 / 544) | 2330 / 580<br>(2336 / 582) | 2333 / 580<br>(2339 / 582) | 2330 / 580<br>(2336 / 582) |
| | All (log-uniform) | 583 / 139<br>(714 / 171) | 705 / 174<br>(834 / 206) | 704 / 174<br>(834 / 206) | 705 / 173<br>(834 / 206) |
| `mathri_gamma_p_p3_x8` | (0, π/2]² | 6196 / 772<br>(5962 / 743) | 6330 / 789<br>(6075 / 758) | 6333 / 788<br>(6081 / 759) | 6335 / 788<br>(6079 / 758) |
| | All (log-uniform) | 1526 / 190<br>(1800 / 224) | 1667 / 207<br>(1934 / 241) | 1668 / 208<br>(1934 / 241) | 1668 / 208<br>(1932 / 240) |
| GSL `gsl_sf_gamma_inc_Q` | (0, π/2]² | 1612 / 1445 | 7278 / 7119 | 2880 / 2714 | 1599 / 1433 |
| | All (log-uniform) | 396 / 293 | 457 / 300 | 466 / 295 | 443 / 288 |
| Cephes `igamc` | (0, π/2]² | 458 / 446 | 461 / 448 | 463 / 451 | 461 / 449 |
| | All (log-uniform) | 148 / 124 | 145 / 120 | 147 / 124 | 145 / 122 |
| pxfm `f_gamma_q` | (0, π/2]² | 614 / 562 | 614 / 562 | 613 / 562 | 614 / 563 |
| | All (log-uniform) | 117 / 84.7 | 117 / 84.8 | 117 / 84.6 | 117 / 85.1 |
| `mathri_gamma_q_p3` | (0, π/2]² | 208 / 165<br>(316 / 267) | 313 / 315<br>(418 / 420) | 312 / 314<br>(416 / 419) | 310 / 311<br>(417 / 419) |
| | All (log-uniform) | 124 / 103<br>(158 / 133) | 224 / 224<br>(257 / 257) | 227 / 226<br>(256 / 255) | 225 / 224<br>(256 / 255) |
| `mathri_gamma_q_p3_x2` | (0, π/2]² | 873 / 409<br>(935 / 443) | 962 / 482<br>(1030 / 515) | 967 / 483<br>(1029 / 515) | 962 / 482<br>(1029 / 514) |
| | All (log-uniform) | 269 / 119<br>(329 / 146) | 368 / 184<br>(429 / 212) | 371 / 184<br>(425 / 212) | 368 / 184<br>(426 / 212) |
| `mathri_gamma_q_p3_x4` | (0, π/2]² | 2236 / 547<br>(2253 / 552) | 2342 / 583<br>(2352 / 585) | 2343 / 583<br>(2352 / 586) | 2344 / 583<br>(2351 / 586) |
| | All (log-uniform) | 603 / 142<br>(738 / 175) | 711 / 175<br>(842 / 209) | 712 / 176<br>(841 / 208) | 712 / 175<br>(841 / 208) |
| `mathri_gamma_q_p3_x8` | (0, π/2]² | 6237 / 777<br>(6011 / 749) | 6357 / 794<br>(6132 / 765) | 6353 / 793<br>(6132 / 764) | 6350 / 792<br>(6132 / 765) |
| | All (log-uniform) | 1560 / 195<br>(1833 / 228) | 1694 / 211<br>(1957 / 245) | 1695 / 211<br>(1958 / 244) | 1694 / 211<br>(1959 / 244) |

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
* `exp`, `expm1` and `log` are the bodies of FMA-free `_p0` programs of binary64.
* Around `x = a` the difference in `E` would cancel. With `w = (x-a)/(x+a)`, `log(x/a) = 2w + 2w³·A(w²)`, so that
  `E = w·((x-a) - 2a·w²·A(w²))`, where little cancels.
* Temme's form is `e^-E·(erfcx(√E)/2 ± S(1/a, w)/√(2πa))`, `+` for `Q` at `x ≥ a` and `-` for `P` at `x < a`. `S` is a polynomial of
  degree 6 in `1/a`, whose coefficients are polynomials of degree 17 to 2 in `w`, the Taylor polynomials at `w = 0`
  (`tools/gen_gammainc.py`). This is one formula for every `a ≥ 8`, up to the largest binary32. `erfcx(z)` is `p(t)/(1 + 2z)`,
  `t = (z-3)/(z+3)`, with one polynomial of degree 17 for all `z ≥ 0`.

They have no FMA, so that both ladders run them.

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
