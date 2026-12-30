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
| `mathri_hypot3f_cr` | [-1, 1]³ | 34.1 / 5.0<br>(34.1 / 5.0) | 197 / 194<br>(194 / 194) | 195 / 194<br>(194 / 194) | 193 / 193<br>(194 / 193) |
| | All (log-uniform) | 34.1 / 5.0<br>(34.1 / 5.0) | 198 / 194<br>(195 / 194) | 193 / 194<br>(194 / 194) | 193 / 193<br>(194 / 193) |
| `mathri_hypot3f_cr_x4` | [-1, 1]³ | 46.1 / 3.6<br>(46.1 / 3.6) | 219 / 55.0<br>(217 / 54.7) | 218 / 55.0<br>(217 / 55.1) | 219 / 54.9<br>(219 / 55.2) |
| | All (log-uniform) | 46.1 / 3.6<br>(46.1 / 3.6) | 219 / 55.0<br>(216 / 54.7) | 217 / 55.1<br>(217 / 54.9) | 219 / 54.9<br>(220 / 55.0) |
| `mathri_hypot3f_cr_x8` | [-1, 1]³ | 80.5 / 4.0<br>(80.7 / 4.0) | 357 / 43.5<br>(357 / 43.5) | 356 / 43.6<br>(357 / 43.6) | 365 / 44.2<br>(365 / 44.2) |
| | All (log-uniform) | 80.7 / 4.0<br>(80.7 / 4.0) | 357 / 43.5<br>(357 / 43.5) | 356 / 43.7<br>(358 / 43.7) | 365 / 44.3<br>(364 / 44.2) |
| `mathri_hypot3f_cr_x16` | [-1, 1]³ | 87.4 / 4.5<br>(86.7 / 4.5) | 549 / 34.1<br>(546 / 33.9) | 546 / 34.0<br>(549 / 34.1) | 557 / 34.6<br>(557 / 34.6) |
| | All (log-uniform) | 87.0 / 4.6<br>(86.8 / 4.5) | 548 / 34.1<br>(545 / 33.9) | 546 / 34.0<br>(546 / 33.9) | 557 / 34.7<br>(557 / 34.7) |
| `mathri_hypot3f_in` | [-1, 1]³ | 76.5 / 16.5<br>(76.5 / 16.5) | 169 / 172<br>(167 / 169) | 167 / 169<br>(166 / 168) | 165 / 168<br>(165 / 168) |
| | All (log-uniform) | 76.5 / 16.5<br>(76.5 / 16.4) | 169 / 172<br>(167 / 169) | 166 / 169<br>(166 / 168) | 165 / 168<br>(165 / 168) |
| `mathri_hypot3f_in_x4` | [-1, 1]³ | 128 / 15.2<br>(128 / 15.0) | 217 / 55.1<br>(216 / 54.7) | 216 / 54.6<br>(215 / 54.4) | 214 / 54.4<br>(214 / 54.4) |
| | All (log-uniform) | 128 / 15.2<br>(128 / 15.2) | 217 / 55.0<br>(216 / 54.7) | 215 / 55.0<br>(215 / 54.5) | 214 / 54.4<br>(215 / 54.4) |
| `mathri_hypot3f_in_x8` | [-1, 1]³ | 249 / 23.5<br>(249 / 23.4) | 341 / 42.2<br>(338 / 42.0) | 339 / 42.0<br>(338 / 42.0) | 339 / 42.0<br>(337 / 42.0) |
| | All (log-uniform) | 249 / 23.4<br>(249 / 23.5) | 340 / 42.1<br>(337 / 42.1) | 339 / 42.0<br>(338 / 42.0) | 339 / 41.9<br>(337 / 41.8) |
| `mathri_hypot3f_in_x16` | [-1, 1]³ | 385 / 24.0<br>(385 / 23.9) | 522 / 32.5<br>(521 / 32.7) | 521 / 32.5<br>(520 / 32.5) | 519 / 32.4<br>(520 / 32.5) |
| | All (log-uniform) | 385 / 23.9<br>(385 / 24.0) | 522 / 32.6<br>(521 / 32.6) | 521 / 32.5<br>(520 / 32.6) | 519 / 32.4<br>(519 / 32.6) |
| GSL `gsl_hypot3` | [-1, 1]³ | 47.2 / 19.0 | 47.2 / 18.1 | 47.4 / 18.0 | 47.3 / 18.0 |
| | All (log-uniform) | 47.3 / 19.0 | 47.2 / 18.0 | 47.4 / 18.0 | 48.0 / 17.0 |
| `mathri_hypot3_p0` | [-1, 1]³ | 55.3 / 5.9<br>(59.7 / 11.8) | 142 / 141<br>(142 / 141) | 141 / 140<br>(138 / 141) | 141 / 141<br>(142 / 141) |
| | All (log-uniform) | 68.0 / 18.8<br>(81.1 / 22.6) | 150 / 153<br>(165 / 164) | 149 / 152<br>(165 / 165) | 149 / 152<br>(163 / 165) |
| `mathri_hypot3_p0_x2` | [-1, 1]³ | 50.1 / 5.3<br>(59.6 / 9.7) | 135 / 66.9<br>(140 / 70.1) | 134 / 66.7<br>(140 / 70.3) | 134 / 66.7<br>(140 / 70.2) |
| | All (log-uniform) | 104 / 23.5<br>(123 / 30.1) | 187 / 94.0<br>(206 / 104) | 186 / 93.7<br>(206 / 104) | 185 / 93.6<br>(206 / 104) |
| `mathri_hypot3_p0_x4` | [-1, 1]³ | 71.1 / 5.5<br>(86.1 / 9.6) | 166 / 39.4<br>(183 / 44.4) | 166 / 39.1<br>(183 / 44.5) | 167 / 39.0<br>(183 / 44.5) |
| | All (log-uniform) | 162 / 24.6<br>(183 / 30.1) | 246 / 60.3<br>(279 / 68.9) | 246 / 60.1<br>(279 / 68.8) | 246 / 59.9<br>(279 / 68.9) |
| `mathri_hypot3_p0_x8` | [-1, 1]³ | 82.6 / 5.4<br>(114 / 9.4) | 192 / 23.6<br>(224 / 27.6) | 192 / 23.8<br>(224 / 27.6) | 192 / 23.8<br>(223 / 27.7) |
| | All (log-uniform) | 223 / 23.9<br>(273 / 31.4) | 355 / 44.0<br>(423 / 52.6) | 356 / 44.0<br>(423 / 52.4) | 355 / 43.9<br>(423 / 52.5) |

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
