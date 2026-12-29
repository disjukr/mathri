# `mathri_hypot3f_*` and `mathri_hypot3_*`: `hypot3(x, y, z) = √(x² + y² + z²)`

The Euclidean norm of three numbers, without spurious overflow or underflow (C++17's three-argument `std::hypot`). As in
C's `hypot`, an infinite argument gives `+∞` even with a NaN; otherwise a NaN gives NaN. Three zeros give `+0`. A result
past the largest finite value is `+∞`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_hypot3` | [-1, 1]³ | 53.2 / 20.0 | 53.2 / 19.0 | 53.6 / 19.0 | 52.0 / 18.0 |
| | All (log-uniform) | 52.1 / 20.0 | 53.2 / 19.0 | 53.8 / 19.0 | 52.0 / 18.0 |
| pxfm `f_hypot3f` | [-1, 1]³ | 33.0 / 6.0 | 33.0 / 6.0 | 33.0 / 6.0 | 33.0 / 6.0 |
| | All (log-uniform) | 13.4 / 7.0 | 13.4 / 6.9 | 13.4 / 7.0 | 13.4 / 7.0 |
| `mathri_hypot3f_cr` | [-1, 1]³ | 34.0 / 5.2<br>(34.0 / 5.1) | 202 / 196<br>(202 / 200) | 202 / 202<br>(202 / 202) | 201 / 197<br>(201 / 201) |
| | All (log-uniform) | 34.0 / 5.1<br>(34.0 / 5.1) | 202 / 201<br>(201 / 198) | 202 / 201<br>(202 / 200) | 201 / 197<br>(201 / 195) |
| `mathri_hypot3f_cr_x4` | [-1, 1]³ | 45.8 / 3.6<br>(45.8 / 3.6) | 226 / 58.1<br>(227 / 58.2) | 229 / 58.1<br>(226 / 58.3) | 229 / 56.9<br>(229 / 56.7) |
| | All (log-uniform) | 45.9 / 3.6<br>(45.8 / 3.6) | 226 / 58.4<br>(228 / 58.1) | 228 / 58.0<br>(225 / 57.9) | 229 / 56.8<br>(229 / 56.7) |
| `mathri_hypot3f_cr_x8` | [-1, 1]³ | 68.4 / 3.8<br>(68.5 / 3.9) | 402 / 49.0<br>(403 / 49.2) | 404 / 49.4<br>(404 / 49.1) | 410 / 49.7<br>(410 / 49.7) |
| | All (log-uniform) | 69.0 / 3.9<br>(68.6 / 3.9) | 403 / 49.0<br>(402 / 49.2) | 404 / 49.4<br>(404 / 49.1) | 410 / 49.7<br>(410 / 49.6) |
| `mathri_hypot3f_cr_x16` | [-1, 1]³ | 79.3 / 4.1<br>(78.7 / 4.1) | 559 / 35.1<br>(559 / 35.2) | 564 / 35.1<br>(558 / 34.7) | 568 / 35.2<br>(568 / 35.2) |
| | All (log-uniform) | 79.9 / 4.0<br>(79.9 / 4.1) | 560 / 35.0<br>(560 / 35.2) | 562 / 35.0<br>(559 / 34.8) | 569 / 35.4<br>(568 / 35.3) |
| `mathri_hypot3f_in` | [-1, 1]³ | 76.5 / 16.5<br>(76.5 / 16.5) | 166 / 170<br>(173 / 173) | 173 / 173<br>(166 / 169) | 167 / 170<br>(168 / 169) |
| | All (log-uniform) | 76.5 / 16.5<br>(76.5 / 16.6) | 166 / 170<br>(173 / 173) | 173 / 173<br>(168 / 170) | 167 / 170<br>(166 / 169) |
| `mathri_hypot3f_in_x4` | [-1, 1]³ | 143 / 20.4<br>(143 / 20.5) | 218 / 55.5<br>(221 / 55.8) | 220 / 55.7<br>(220 / 55.4) | 219 / 55.4<br>(219 / 55.4) |
| | All (log-uniform) | 143 / 20.4<br>(143 / 20.5) | 219 / 55.5<br>(220 / 56.0) | 220 / 55.9<br>(220 / 55.7) | 219 / 55.5<br>(221 / 55.8) |
| `mathri_hypot3f_in_x8` | [-1, 1]³ | 282 / 32.1<br>(282 / 31.7) | 379 / 47.4<br>(380 / 46.9) | 380 / 47.3<br>(379 / 47.0) | 379 / 47.3<br>(379 / 47.0) |
| | All (log-uniform) | 282 / 31.9<br>(282 / 31.8) | 379 / 47.3<br>(380 / 47.0) | 381 / 47.3<br>(378 / 47.0) | 379 / 47.3<br>(379 / 46.9) |
| `mathri_hypot3f_in_x16` | [-1, 1]³ | 412 / 26.1<br>(411 / 26.4) | 539 / 33.7<br>(541 / 33.7) | 541 / 33.7<br>(537 / 33.6) | 539 / 33.6<br>(539 / 33.6) |
| | All (log-uniform) | 413 / 26.5<br>(413 / 26.6) | 538 / 33.5<br>(541 / 33.7) | 542 / 33.7<br>(538 / 33.6) | 539 / 33.7<br>(538 / 33.7) |
| GSL `gsl_hypot3` | [-1, 1]³ | 47.2 / 19.0 | 47.2 / 18.1 | 47.4 / 18.0 | 47.3 / 18.0 |
| | All (log-uniform) | 47.3 / 19.0 | 47.2 / 18.0 | 47.4 / 18.0 | 48.0 / 17.0 |
| `mathri_hypot3_p0` | [-1, 1]³ | 55.0 / 6.0<br>(59.6 / 11.9) | 145 / 145<br>(144 / 145) | 143 / 145<br>(145 / 146) | 144 / 145<br>(145 / 146) |
| | All (log-uniform) | 68.6 / 19.9<br>(81.5 / 23.8) | 156 / 158<br>(169 / 171) | 157 / 158<br>(169 / 170) | 159 / 159<br>(170 / 170) |
| `mathri_hypot3_p0_x2` | [-1, 1]³ | 50.0 / 5.2<br>(59.3 / 9.3) | 133 / 68.9<br>(141 / 72.5) | 135 / 69.0<br>(140 / 72.8) | 133 / 69.1<br>(140 / 72.1) |
| | All (log-uniform) | 105 / 23.5<br>(121 / 29.9) | 185 / 95.4<br>(205 / 105) | 186 / 95.3<br>(204 / 105) | 186 / 95.5<br>(204 / 105) |
| `mathri_hypot3_p0_x4` | [-1, 1]³ | 71.8 / 5.5<br>(89.5 / 9.8) | 165 / 38.5<br>(180 / 43.8) | 166 / 38.7<br>(182 / 43.9) | 165 / 38.5<br>(181 / 43.6) |
| | All (log-uniform) | 153 / 24.8<br>(179 / 30.2) | 253 / 60.9<br>(279 / 68.9) | 252 / 61.1<br>(280 / 69.2) | 253 / 60.6<br>(281 / 68.8) |
| `mathri_hypot3_p0_x8` | [-1, 1]³ | 83.3 / 6.2<br>(115 / 9.8) | 194 / 24.3<br>(224 / 27.3) | 194 / 23.9<br>(224 / 27.7) | 197 / 24.1<br>(223 / 27.7) |
| | All (log-uniform) | 203 / 23.3<br>(255 / 29.2) | 348 / 42.8<br>(404 / 50.0) | 346 / 42.9<br>(402 / 50.0) | 347 / 42.9<br>(404 / 50.1) |

## The programs

Neither has an axiom (`Mathri/Special/Hypot3`).

* **binary32** (`_cr`) takes the magnitudes to binary64, where the three squares are exact; their sum takes two rounded
  additions and the square root a third rounding. The result is within about `2·2⁻⁵³` of the true root, which decides
  the rounding to binary32 unless its low bits are those of a midpoint `m` between two binary32 values. Then, in a cold
  path, with the squares in order `big ≥ mid ≥ sm`, `m² - big` is exact and the sign of `((m² - big) - mid) - sm` is
  that of `m² - x² - y² - z²`. One program, without FMA, serves every target.
* **binary32, interval** (`Mathri/Special/Hypot3/F32/IN`): from the `_cr` result `c`, the float nearest the root, the
  side of the root is found as for a midpoint, with `c` in place of `m`; the ends are `c` and its neighbour on that side,
  and `[max, +∞]` above the largest float.
* **binary64** (`_p0`, within one ulp): `a` is the largest magnitude, chosen by selects, and `b`, `c` the others. The
  squares and their errors (FMA, or Dekker's split without it), and the exact errors of the two additions, give the
  radicand to within `2⁻¹⁰¹`, relatively, before its square root. One test sends `a` outside `[2⁻³⁰⁰, 2³⁰⁰)` and every
  special input to a cold path, which scales by `2^±700`.

No correctly rounded binary64 program has been written. Since the function is algebraic, one would need no search of hard
cases.

## Proofs

`Mathri.Special.Hypot3.F32.hypF_spec`, `Mathri.Special.Hypot3.F32.inF_spec` (the strict enclosure) and `Mathri.Special.Hypot3.F64.hypF_spec`, on every input.

## Tests

`tests/ext_hypot3.c` compares with MPFR (the three squares summed with one rounding) on random inputs of every magnitude,
on arguments of about the same size, at the edges of the ranges and, for binary32, on quadruples with an integer norm
(`tools/check_ext.py`).
