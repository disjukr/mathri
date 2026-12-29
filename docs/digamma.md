# `mathri_digammaf_*` and `mathri_digamma_*`: `digamma(x) = Γ'(x)/Γ(x)`

`ψ(x)`, the derivative of `log Γ`, defined here by `ψ(x) = -γ + ∑ (1/(n + 1) - 1/(n + x))` over `n ≥ 0`. It has a pole at `0` and at every negative integer, one positive zero (1.4616…) and one zero between each two neighbouring poles.

| | promise of `_p0` |
|---|---|
| `mathri_digammaf_p0` | within an ulp at every finite `x` that is not a pole |
| `mathri_digamma_p0` | `x > 0`: within an ulp; `x < 0`, not a pole: within an ulp or within `2^-53`, whichever is larger |

An ulp of `ψ(x)` is `2^-53` or more where `|ψ(x)| ≥ 1/2`, so that the second promise is weaker than the first only next to the zeros of the negative axis. Binary32 has no such exception: `|ψ(x)| ≥ 2^-28` at each negative binary32 number (`Mathri.Special.Digamma.F32.neg_low`; the smallest is about `2^-27.16`, at `-0x1.0b2f02p+6`).

`+0` gives `-∞` and `-0` gives `+∞`, as `-1/x` does (divide-by-zero), `+∞` gives `+∞`, and the negative integers, `-∞` and NaN give NaN. The C standard has no such function. A negative finite `x` with `|x| ≥ 2^52` in binary64, or `2^23` in binary32, is an integer.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_psi` | [-π/2, π/2] | 313 / 165 | 313 / 166 | 312 / 165 | 313 / 164 |
| | All (log-uniform) | 192 / 99.3 | 193 / 98.8 | 193 / 99.2 | 194 / 98.9 |
| Cephes `psif` | [-π/2, π/2] | 189 / 74.1 | 189 / 74.6 | 189 / 74.5 | 190 / 74.5 |
| | All (log-uniform) | 134 / 57.2 | 134 / 57.3 | 151 / 62.4 | 134 / 57.3 |
| pxfm `f_digammaf` | [-π/2, π/2] | 83.0 / 29.4 | 83.2 / 29.4 | 83.3 / 29.3 | 83.3 / 29.4 |
| | All (log-uniform) | 56.7 / 28.4 | 56.6 / 28.3 | 56.5 / 28.5 | 56.5 / 28.4 |
| `mathri_digammaf_p0` | [-π/2, π/2] | 73.2 / 28.9<br>(105 / 39.2) | 159 / 160<br>(191 / 191) | 159 / 160<br>(191 / 190) | 159 / 160<br>(192 / 191) |
| | All (log-uniform) | 73.6 / 40.8<br>(88.8 / 47.7) | 159 / 157<br>(170 / 173) | 158 / 157<br>(171 / 173) | 159 / 157<br>(170 / 172) |
| `mathri_digammaf_p0_x4` | [-π/2, π/2] | 203 / 38.7<br>(276 / 53.0) | 287 / 73.4<br>(360 / 90.6) | 288 / 73.6<br>(360 / 90.6) | 288 / 73.6<br>(360 / 90.8) |
| | All (log-uniform) | 228 / 52.8<br>(283 / 66.7) | 314 / 78.8<br>(371 / 93.2) | 314 / 78.6<br>(371 / 93.1) | 314 / 78.9<br>(372 / 93.2) |
| `mathri_digammaf_p0_x8` | [-π/2, π/2] | 350 / 38.0<br>(481 / 54.3) | 447 / 54.5<br>(581 / 71.3) | 447 / 54.8<br>(580 / 71.2) | 446 / 54.5<br>(580 / 71.1) |
| | All (log-uniform) | 514 / 62.7<br>(669 / 81.2) | 616 / 75.5<br>(769 / 94.5) | 615 / 75.4<br>(767 / 94.6) | 615 / 75.5<br>(769 / 94.6) |
| `mathri_digammaf_p0_x16` | [-π/2, π/2] | 668 / 39.9<br>(1091 / 66.3) | 785 / 48.4<br>(1203 / 74.2) | 785 / 48.4<br>(1206 / 74.4) | 784 / 48.5<br>(1202 / 74.3) |
| | All (log-uniform) | 1120 / 70.0<br>(1586 / 99.0) | 1235 / 76.7<br>(1692 / 105) | 1233 / 76.5<br>(1693 / 105) | 1234 / 76.5<br>(1694 / 105) |
| GSL `gsl_sf_psi` | [-π/2, π/2] | 308 / 168 | 308 / 167 | 307 / 167 | 306 / 167 |
| | All (log-uniform) | 168 / 80.4 | 167 / 80.1 | 170 / 80.5 | 170 / 79.9 |
| Cephes `psi` | [-π/2, π/2] | 182 / 120 | 182 / 118 | 183 / 118 | 183 / 119 |
| | All (log-uniform) | 110 / 72.6 | 111 / 70.6 | 124 / 77.9 | 110 / 70.6 |
| pxfm `f_digamma` | [-π/2, π/2] | 119 / 46.8 | 119 / 46.1 | 119 / 46.1 | 119 / 46.1 |
| | All (log-uniform) | 97.6 / 43.9 | 96.9 / 42.3 | 97.4 / 43.1 | 96.6 / 42.2 |
| `mathri_digamma_p0` | [-π/2, π/2] | 67.4 / 26.7<br>(99.1 / 36.8) | 153 / 154<br>(189 / 190) | 153 / 154<br>(189 / 190) | 153 / 154<br>(189 / 190) |
| | All (log-uniform) | 43.1 / 23.4<br>(49.9 / 26.9) | 128 / 128<br>(134 / 135) | 128 / 128<br>(134 / 135) | 128 / 128<br>(134 / 135) |
| `mathri_digamma_p0_x2` | [-π/2, π/2] | 124 / 40.2<br>(168 / 52.8) | 212 / 109<br>(255 / 129) | 212 / 109<br>(255 / 129) | 212 / 109<br>(255 / 129) |
| | All (log-uniform) | 96.3 / 32.5<br>(104 / 35.8) | 183 / 91.8<br>(189 / 95.8) | 183 / 92.0<br>(189 / 95.9) | 183 / 91.8<br>(189 / 95.9) |
| `mathri_digamma_p0_x4` | [-π/2, π/2] | 217 / 38.9<br>(296 / 54.4) | 312 / 75.5<br>(397 / 95.9) | 312 / 75.5<br>(396 / 96.2) | 312 / 75.6<br>(397 / 96.3) |
| | All (log-uniform) | 164 / 34.4<br>(188 / 41.0) | 260 / 62.4<br>(293 / 70.0) | 260 / 62.2<br>(293 / 69.9) | 260 / 62.4<br>(293 / 69.7) |
| `mathri_digamma_p0_x8` | [-π/2, π/2] | 343 / 37.8<br>(469 / 53.0) | 448 / 55.1<br>(574 / 70.7) | 445 / 54.9<br>(573 / 70.7) | 447 / 55.1<br>(573 / 70.7) |
| | All (log-uniform) | 333 / 39.8<br>(404 / 49.2) | 440 / 54.2<br>(513 / 63.2) | 440 / 54.2<br>(513 / 63.4) | 440 / 54.2<br>(513 / 63.3) |

## The binary64 program

`Mathri/Special/Digamma/F64/Fn.lean`, with `a = |x|`, one text with FMA or without:

    1 ≤ x < 16                 ψ(c + z), c the center of the interval of x, z = x - c exact
    2^-60 ≤ x < 1              ψ(1 + x) - 1/x
    -15 < x ≤ -2^-60           ψ(1 + a) + π·cot(πa)
    x ≥ 15                     the asymptotic series
    -2^52 < x ≤ -15            the asymptotic series of ψ(1 + a), + π·cot(πa)
    otherwise, out of line     -1/x (|x| < 2^-60), the overflows, the ends

* **The table** has 16 intervals to each binade of `[1, 16)`. A row holds the polynomial of `ψ(c + z)`, its first coefficients as pairs, and `c` and `c - 1`; the kernel is that of the rows of `erf` (`Mathri.Erf.rowKerF`) and gives a pair `s + l`. For `ψ(1 + a)` the row is that of `1 + a` rounded, and `z = a - (c - 1)`, so that the rounding of `1 + a` costs nothing.
* **The positive zero.** The row of `[23/16, 3/2)` is centered on the double next to the zero, and its constant term is `ψ(c)` as a pair. The result is then relatively accurate on both sides of the zero.
* **The asymptotic series** is `log x - 1/(2x) - 1/(12x²) + …`: the pair of `log` from the kernel of the binary64 `log2` and its table.
* **The cotangent** is `-tan(π(v + 1/2))` for `v = a - n`, `n` the nearest integer (exact), by the kernel of the binary64 `tanpi`, as a pair. At `v = 0` there is a pole: NaN.
* **The sum** of the two pairs is made by TwoSum, so that the error is that of the pairs. Next to a zero at negative `x` the two pairs cancel, and the error of each, below `2^-54` in absolute value there, is what remains: this is why the promise is not relative. A relative one would need the zeros themselves to twice the precision, and there are about `2^52` of them.

## The binary32 program

`mathri_digammaf_p0` is the binary64 program followed by one rounding (`Mathri/Special/Digamma/F32/P0/Spec.lean`). The binary64 result is within an ulp or `2^-53`; as `|ψ| ≥ 2^-28`, its relative error is at most `2^-25`, half an ulp of binary32 at the most, and the rounding adds the other half.

## The proof

There is no axiom.

* `ψ` and its derivatives `ψ^(k)(x) = ±k!·ζ(k + 1, x)` come from their series (`Mathri/Special/Digamma/Real.lean`); the Hurwitz zeta values are enclosed by a partial sum and the Euler–Maclaurin tail in integers (`Mathri/Special/Real/HzEncl.lean`, `Mathri/Special/Digamma/Encl.lean`).
* A row is checked by the Taylor polynomial of `ψ` at its center: the kernel's polynomial less the Taylor one is bounded by its coefficients, and the rounding errors by a run of the kernel on bounds (`rowOK`, `Cert/Rows0`–`Rows7`). `rowOK_spec` turns the check into a bound over the reals.
* The row of the zero is checked for each binade of `|x - c|`, and on the 7 doubles next to the zero one by one (`Mathri/Special/Digamma/F64/Zero.lean`, `Cert/Pts`).
* The series and the logarithm are bounded with `Mathri.IR.SL`.
* `neg_low`: `ψ` increases between two poles, so that two enclosures at two neighbouring binary32 numbers, one below `-2^-28` and one above `2^-28`, settle an interval between poles. Up to `512` each interval has its check. Beyond, `ψ(-n - f)` is close to `log n + π·cot(πf)` and one check serves the binade, for each of the possible fractions next to the zero (`Mathri/Special/Digamma/F32/{Low,Neg}.lean`).

`tools/gen_digamma.py` writes the table and the data of all checks.

## Tests

`tests/ext_digamma.c` compares with MPFR's `mpfr_digamma` at 260 bits, itself checked by `ψ(x + 1) - ψ(x) = 1/x`, on random inputs of every magnitude, next to the positive zero, next to the zeros of the negative axis, and at the ends.
