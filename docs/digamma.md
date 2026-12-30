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
| `mathri_digammaf_p0` | [-π/2, π/2] | 74.3 / 28.6<br>(106 / 39.1) | 161 / 160<br>(195 / 195) | 161 / 161<br>(195 / 195) | 161 / 162<br>(194 / 195) |
| | All (log-uniform) | 73.9 / 40.1<br>(88.9 / 47.0) | 159 / 157<br>(170 / 173) | 159 / 157<br>(170 / 173) | 159 / 157<br>(170 / 173) |
| `mathri_digammaf_p0_x4` | [-π/2, π/2] | 195 / 37.0<br>(268 / 50.4) | 278 / 71.2<br>(352 / 89.3) | 278 / 71.4<br>(352 / 89.3) | 278 / 71.3<br>(352 / 89.5) |
| | All (log-uniform) | 227 / 53.0<br>(283 / 66.8) | 310 / 77.7<br>(366 / 91.6) | 309 / 77.9<br>(367 / 92.0) | 310 / 77.9<br>(367 / 91.8) |
| `mathri_digammaf_p0_x8` | [-π/2, π/2] | 330 / 35.7<br>(442 / 50.1) | 427 / 52.4<br>(537 / 66.2) | 426 / 52.6<br>(537 / 66.3) | 428 / 52.6<br>(537 / 66.3) |
| | All (log-uniform) | 496 / 59.7<br>(647 / 78.7) | 600 / 74.0<br>(749 / 92.1) | 600 / 74.0<br>(747 / 92.0) | 600 / 74.0<br>(747 / 91.8) |
| `mathri_digammaf_p0_x16` | [-π/2, π/2] | 620 / 36.0<br>(1031 / 62.6) | 736 / 45.3<br>(1139 / 70.4) | 736 / 45.3<br>(1138 / 70.4) | 735 / 45.3<br>(1140 / 70.4) |
| | All (log-uniform) | 1068 / 66.0<br>(1501 / 93.2) | 1171 / 72.5<br>(1614 / 100) | 1173 / 72.7<br>(1613 / 100) | 1172 / 72.7<br>(1614 / 100) |
| GSL `gsl_sf_psi` | [-π/2, π/2] | 308 / 168 | 308 / 167 | 307 / 167 | 306 / 167 |
| | All (log-uniform) | 168 / 80.4 | 167 / 80.1 | 170 / 80.5 | 170 / 79.9 |
| Cephes `psi` | [-π/2, π/2] | 182 / 120 | 182 / 118 | 183 / 118 | 183 / 119 |
| | All (log-uniform) | 110 / 72.6 | 111 / 70.6 | 124 / 77.9 | 110 / 70.6 |
| pxfm `f_digamma` | [-π/2, π/2] | 119 / 46.8 | 119 / 46.1 | 119 / 46.1 | 119 / 46.1 |
| | All (log-uniform) | 97.6 / 43.9 | 96.9 / 42.3 | 97.4 / 43.1 | 96.6 / 42.2 |
| `mathri_digamma_p0` | [-π/2, π/2] | 68.2 / 26.0<br>(99.6 / 36.7) | 154 / 153<br>(190 / 188) | 154 / 153<br>(189 / 189) | 154 / 154<br>(190 / 188) |
| | All (log-uniform) | 43.1 / 23.2<br>(50.2 / 26.9) | 128 / 129<br>(135 / 135) | 127 / 129<br>(135 / 135) | 128 / 129<br>(135 / 133) |
| `mathri_digamma_p0_x2` | [-π/2, π/2] | 122 / 38.3<br>(162 / 50.5) | 209 / 107<br>(250 / 127) | 209 / 107<br>(250 / 127) | 209 / 107<br>(250 / 127) |
| | All (log-uniform) | 95.5 / 32.0<br>(105 / 35.7) | 182 / 93.1<br>(190 / 95.9) | 182 / 93.5<br>(190 / 96.0) | 182 / 93.2<br>(190 / 96.0) |
| `mathri_digamma_p0_x4` | [-π/2, π/2] | 207 / 37.2<br>(284 / 51.9) | 302 / 73.2<br>(384 / 93.8) | 301 / 73.2<br>(384 / 93.7) | 301 / 73.1<br>(384 / 93.8) |
| | All (log-uniform) | 165 / 34.9<br>(195 / 43.2) | 258 / 61.6<br>(294 / 70.5) | 258 / 61.5<br>(295 / 70.7) | 258 / 61.5<br>(294 / 70.5) |
| `mathri_digamma_p0_x8` | [-π/2, π/2] | 324 / 35.3<br>(433 / 49.5) | 425 / 52.2<br>(536 / 66.0) | 425 / 52.1<br>(536 / 66.0) | 425 / 52.1<br>(536 / 66.0) |
| | All (log-uniform) | 331 / 39.7<br>(401 / 48.8) | 443 / 54.2<br>(513 / 62.9) | 443 / 54.4<br>(511 / 62.6) | 443 / 54.3<br>(512 / 62.9) |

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

* `ψ` and its derivatives `ψ^(k)(x) = ±k!·ζ(k + 1, x)` come from their series (`Mathri/Special/Digamma/Real.lean`); the Hurwitz zeta values are enclosed by a partial sum and the Euler–Maclaurin tail in integers (`Mathri/Real/HzEncl.lean`, `Mathri/Special/Digamma/Encl.lean`).
* A row is checked by the Taylor polynomial of `ψ` at its center: the kernel's polynomial less the Taylor one is bounded by its coefficients, and the rounding errors by a run of the kernel on bounds (`rowOK`, `Cert/Rows0`–`Rows7`). `rowOK_spec` turns the check into a bound over the reals.
* The row of the zero is checked for each binade of `|x - c|`, and on the 7 doubles next to the zero one by one (`Mathri/Special/Digamma/F64/Zero.lean`, `Cert/Pts`).
* The series and the logarithm are bounded with `Mathri.IR.SL`.
* `neg_low`: `ψ` increases between two poles, so that two enclosures at two neighbouring binary32 numbers, one below `-2^-28` and one above `2^-28`, settle an interval between poles. Up to `512` each interval has its check. Beyond, `ψ(-n - f)` is close to `log n + π·cot(πf)` and one check serves the binade, for each of the possible fractions next to the zero (`Mathri/Special/Digamma/F32/{Low,Neg}.lean`).

`tools/gen_digamma.py` writes the table and the data of all checks.

## Tests

`tests/ext_digamma.c` compares with MPFR's `mpfr_digamma` at 260 bits, itself checked by `ψ(x + 1) - ψ(x) = 1/x`, on random inputs of every magnitude, next to the positive zero, next to the zeros of the negative axis, and at the ends.
