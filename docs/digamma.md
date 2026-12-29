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
| `mathri_digammaf_p0` | [-π/2, π/2] | 74.7 / 28.9<br>(106 / 39.1) | 161 / 162<br>(195 / 195) | 161 / 160<br>(195 / 195) | 161 / 162<br>(195 / 195) |
| | All (log-uniform) | 73.6 / 41.0<br>(88.9 / 47.5) | 159 / 157<br>(170 / 173) | 159 / 157<br>(171 / 173) | 159 / 157<br>(170 / 173) |
| `mathri_digammaf_p0_x4` | [-π/2, π/2] | 195 / 37.1<br>(265 / 50.5) | 279 / 71.7<br>(348 / 87.9) | 279 / 71.5<br>(348 / 87.8) | 279 / 71.5<br>(348 / 87.7) |
| | All (log-uniform) | 226 / 52.2<br>(277 / 65.0) | 312 / 78.3<br>(362 / 91.2) | 312 / 78.2<br>(363 / 91.3) | 312 / 78.1<br>(362 / 91.0) |
| `mathri_digammaf_p0_x8` | [-π/2, π/2] | 334 / 36.1<br>(446 / 50.6) | 433 / 53.4<br>(552 / 68.0) | 432 / 53.3<br>(551 / 67.9) | 432 / 53.3<br>(549 / 68.0) |
| | All (log-uniform) | 503 / 61.2<br>(646 / 78.3) | 603 / 74.5<br>(745 / 91.8) | 601 / 74.2<br>(746 / 91.6) | 602 / 74.2<br>(747 / 91.7) |
| `mathri_digammaf_p0_x16` | [-π/2, π/2] | 639 / 38.1<br>(1056 / 64.4) | 761 / 46.9<br>(1165 / 71.8) | 761 / 46.8<br>(1164 / 71.9) | 758 / 46.9<br>(1165 / 72.0) |
| | All (log-uniform) | 1086 / 67.8<br>(1540 / 96.0) | 1196 / 74.3<br>(1649 / 103) | 1196 / 74.5<br>(1652 / 103) | 1194 / 74.2<br>(1650 / 103) |
| GSL `gsl_sf_psi` | [-π/2, π/2] | 308 / 168 | 308 / 167 | 307 / 167 | 306 / 167 |
| | All (log-uniform) | 168 / 80.4 | 167 / 80.1 | 170 / 80.5 | 170 / 79.9 |
| Cephes `psi` | [-π/2, π/2] | 182 / 120 | 182 / 118 | 183 / 118 | 183 / 119 |
| | All (log-uniform) | 110 / 72.6 | 111 / 70.6 | 124 / 77.9 | 110 / 70.6 |
| pxfm `f_digamma` | [-π/2, π/2] | 119 / 46.8 | 119 / 46.1 | 119 / 46.1 | 119 / 46.1 |
| | All (log-uniform) | 97.6 / 43.9 | 96.9 / 42.3 | 97.4 / 43.1 | 96.6 / 42.2 |
| `mathri_digamma_p0` | [-π/2, π/2] | 68.2 / 26.4<br>(100 / 36.7) | 153 / 153<br>(188 / 190) | 155 / 153<br>(188 / 189) | 155 / 154<br>(188 / 189) |
| | All (log-uniform) | 43.0 / 23.4<br>(50.1 / 27.0) | 128 / 128<br>(134 / 135) | 127 / 128<br>(134 / 135) | 127 / 128<br>(134 / 135) |
| `mathri_digamma_p0_x2` | [-π/2, π/2] | 122 / 38.2<br>(161 / 50.4) | 207 / 106<br>(248 / 126) | 207 / 106<br>(249 / 126) | 207 / 106<br>(248 / 126) |
| | All (log-uniform) | 95.5 / 31.9<br>(104 / 35.6) | 181 / 93.3<br>(190 / 95.9) | 182 / 93.4<br>(190 / 96.0) | 182 / 93.0<br>(189 / 96.0) |
| `mathri_digamma_p0_x4` | [-π/2, π/2] | 209 / 37.5<br>(282 / 51.7) | 304 / 73.9<br>(380 / 92.3) | 304 / 73.7<br>(380 / 92.1) | 303 / 73.8<br>(381 / 92.7) |
| | All (log-uniform) | 165 / 34.3<br>(190 / 41.1) | 260 / 62.2<br>(291 / 69.7) | 259 / 62.1<br>(291 / 69.4) | 259 / 62.3<br>(291 / 69.6) |
| `mathri_digamma_p0_x8` | [-π/2, π/2] | 332 / 36.2<br>(437 / 50.5) | 436 / 53.6<br>(551 / 67.9) | 436 / 53.7<br>(553 / 68.2) | 437 / 53.7<br>(551 / 68.0) |
| | All (log-uniform) | 336 / 40.5<br>(398 / 48.3) | 442 / 54.2<br>(507 / 62.4) | 442 / 54.2<br>(508 / 62.5) | 443 / 54.2<br>(507 / 62.5) |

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
