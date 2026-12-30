# `mathri_riemann_zetaf_*` and `mathri_riemann_zeta_*`: the Riemann zeta function `ζ(s)`

C++17's `std::riemann_zeta`, at every real `s`. The pole `s = 1` gives `+∞`, the limit from the right (with the
division by zero raised), as libstdc++ and MSVC's library do; the trivial zeros, the negative even integers, give a
zero exactly; `s ≥ 55` (binary32: 32) and `+∞` give 1. For `s → -∞` the function oscillates with a growing amplitude,
so that it overflows between the zeros, to the infinity of its sign: from about `s = -260` in binary64, `-66` in
binary32. `-∞`, where there is no limit, and NaN give NaN. The two-argument `zeta(s, q)` is Hurwitz's
([zeta.md](zeta.md)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_zeta` | [-π/2, π/2] | 287 / 156 | 287 / 156 | 288 / 156 | 287 / 156 |
| | All (log-uniform) | 191 / 120 | 190 / 120 | 201 / 124 | 190 / 119 |
| Cephes `zetacf` | [-π/2, π/2] | 301 / 247 | 304 / 244 | 305 / 247 | 304 / 245 |
| | All (log-uniform) | 141 / 86.1 | 136 / 78.8 | 161 / 109 | 136 / 78.6 |
| `mathri_riemann_zetaf_p0` | [-π/2, π/2] | 50.8 / 8.1<br>(—) | 131 / 132<br>(—) | 131 / 132<br>(—) | 131 / 132<br>(—) |
| | All (log-uniform) | 45.4 / 23.8<br>(—) | 130 / 129<br>(—) | 130 / 129<br>(—) | 130 / 129<br>(—) |
| `mathri_riemann_zetaf_p0_x4` | [-π/2, π/2] | 81.1 / 10.1<br>(—) | 164 / 41.2<br>(—) | 164 / 41.2<br>(—) | 164 / 41.2<br>(—) |
| | All (log-uniform) | 87.6 / 13.9<br>(—) | 169 / 42.6<br>(—) | 169 / 42.6<br>(—) | 169 / 42.5<br>(—) |
| `mathri_riemann_zetaf_p0_x8` | [-π/2, π/2] | 125 / 11.1<br>(—) | 219 / 25.8<br>(—) | 219 / 25.8<br>(—) | 219 / 25.8<br>(—) |
| | All (log-uniform) | 135 / 13.4<br>(—) | 234 / 27.6<br>(—) | 234 / 27.6<br>(—) | 234 / 27.7<br>(—) |
| `mathri_riemann_zetaf_p0_x16` | [-π/2, π/2] | 166 / 8.9<br>(—) | 286 / 17.6<br>(—) | 285 / 17.6<br>(—) | 286 / 17.6<br>(—) |
| | All (log-uniform) | 206 / 11.3<br>(—) | 313 / 19.3<br>(—) | 313 / 19.3<br>(—) | 313 / 19.3<br>(—) |
| `mathri_riemann_zetaf_p0_nofma` | [-π/2, π/2] | —<br>(56.1 / 11.7) | —<br>(134 / 137) | —<br>(134 / 137) | —<br>(134 / 137) |
| | All (log-uniform) | —<br>(48.6 / 24.8) | —<br>(133 / 132) | —<br>(133 / 132) | —<br>(133 / 132) |
| `mathri_riemann_zetaf_p0_nofma_x4` | [-π/2, π/2] | —<br>(85.6 / 11.2) | —<br>(169 / 42.7) | —<br>(168 / 42.6) | —<br>(169 / 42.6) |
| | All (log-uniform) | —<br>(92.1 / 16.1) | —<br>(174 / 44.2) | —<br>(174 / 44.0) | —<br>(174 / 44.0) |
| `mathri_riemann_zetaf_p0_nofma_x8` | [-π/2, π/2] | —<br>(130 / 10.9) | —<br>(228 / 26.9) | —<br>(228 / 26.9) | —<br>(228 / 26.9) |
| | All (log-uniform) | —<br>(146 / 14.1) | —<br>(245 / 29.1) | —<br>(245 / 29.0) | —<br>(244 / 29.1) |
| `mathri_riemann_zetaf_p0_nofma_x16` | [-π/2, π/2] | —<br>(179 / 10.2) | —<br>(299 / 18.1) | —<br>(300 / 18.0) | —<br>(300 / 18.0) |
| | All (log-uniform) | —<br>(229 / 13.3) | —<br>(325 / 19.6) | —<br>(326 / 19.6) | —<br>(326 / 19.6) |
| GSL `gsl_sf_zeta` | [-π/2, π/2] | 281 / 153 | 281 / 153 | 281 / 153 | 281 / 153 |
| | All (log-uniform) | 153 / 88.1 | 153 / 88.4 | 164 / 98.5 | 153 / 88.2 |
| Cephes `zetac` | [-π/2, π/2] | 429 / 382 | 432 / 381 | 428 / 382 | 432 / 389 |
| | All (log-uniform) | 159 / 116 | 150 / 110 | 208 / 167 | 149 / 107 |
| `mathri_riemann_zeta_p0` | [-π/2, π/2] | 70.7 / 22.2<br>(87.0 / 33.1) | 159 / 157<br>(170 / 173) | 155 / 155<br>(167 / 173) | 159 / 157<br>(170 / 173) |
| | All (log-uniform) | 26.7 / 23.5<br>(27.2 / 23.9) | 112 / 111<br>(112 / 112) | 112 / 111<br>(112 / 112) | 112 / 111<br>(112 / 112) |
| `mathri_riemann_zeta_p0_x2` | [-π/2, π/2] | 126 / 33.9<br>(146 / 44.2) | 215 / 107<br>(232 / 118) | 215 / 107<br>(232 / 117) | 216 / 107<br>(233 / 117) |
| | All (log-uniform) | 66.5 / 27.6<br>(71.8 / 30.5) | 167 / 78.0<br>(161 / 77.2) | 160 / 78.1<br>(162 / 77.4) | 167 / 78.2<br>(169 / 77.1) |
| `mathri_riemann_zeta_p0_x4` | [-π/2, π/2] | 202 / 37.5<br>(244 / 48.8) | 290 / 70.7<br>(336 / 82.7) | 290 / 70.7<br>(337 / 82.7) | 289 / 70.7<br>(337 / 82.7) |
| | All (log-uniform) | 136 / 30.6<br>(140 / 32.3) | 229 / 54.9<br>(234 / 55.9) | 229 / 54.4<br>(235 / 56.1) | 232 / 54.9<br>(234 / 55.4) |
| `mathri_riemann_zeta_p0_x8` | [-π/2, π/2] | 358 / 40.4<br>(468 / 54.6) | 459 / 56.9<br>(575 / 70.8) | 458 / 56.8<br>(577 / 71.0) | 460 / 56.8<br>(578 / 71.0) |
| | All (log-uniform) | 272 / 32.9<br>(291 / 35.2) | 382 / 46.7<br>(411 / 50.3) | 382 / 46.8<br>(410 / 50.3) | 382 / 46.7<br>(410 / 50.3) |

## The binary32 program

`mathri_riemann_zetaf_p0` (`Mathri/Special/RiemannZeta/F32/Fn.lean`) is within an ulp on every finite input except the
pole, with no axiom (`Mathri.Special.RiemannZeta.F32.fn_spec`), with FMA and without. It works in binary64 and rounds
once. For `-80 ≤ s < 32`, with `c` the even integer nearest `s` and `h = s - c` (exact, `|h| ≤ 1`):

    c < 0     ζ(s) = h·P(h)                 the trivial zero c is divided out
    c ≥ 0     ζ(s) = 1/(s - 1) + P(h)

`P` has degree 14 and a row of the table for each `c` (8 KB), evaluated by Estrin's scheme. Both forms are computed and one
is selected. Below `-80` the result is a zero or an infinity, which `s mod 4` decides.

## The binary64 program

`mathri_riemann_zeta_p0` (`Mathri/Special/RiemannZeta/F64/Fn.lean`) is within an ulp on every finite input except the
pole, with no axiom (`Mathri.Special.RiemannZeta.F64.fn_spec`), with FMA and without:

    2^-60 ≤ |s|, -269 < s < 55       c < 0: h·R(h)·e^(λh - 4)·2^k     of degree 21
                                     c ≥ 0: P(h) + 1/(s - 1)          of degree 14
    |s| < 2^-60                      -1/2
    s ≥ 55                           1
    s ≤ -269                         ±∞ by the sign of ζ(s), 0 at the even integers

* Near `s = -200`, `ζ(c + h)` changes by a factor of hundreds over one cell. The factor `e^(λh)`, `λ` near the logarithmic
  derivative at the zero `c`, flattens it, so that one degree serves every row. The exponential is a pair of binary64
  numbers; the power `2^k` restores the scale at the end, subnormal steps and the overflow included.
* The leading coefficients are pairs, and the products and sums with them keep their errors.
* `1/(s - 1)` is not exact: the quotient comes with its remainder, as a pair, before it is added to `P(h)`.
* The table has a row for each even `c` from `-268` to `54`: 4096 words, 32 KB.

## Proof

The certificates compare every row with the zeta function itself, in the kernel of Lean, with integer arithmetic
only (`tools/gen_riemann_zeta.py`, `tools/gen_riemann_zeta64.py`):

* Euler and Maclaurin's formula, with its remainder bounded, holds at every real `s > 1 - 2k`, `s ≠ 1`, by analytic
  continuation (`Mathri.Special.RiemannZeta.zeta_eq_em`, `zeta_em_le`), so that the same check serves the cells from
  `c = -24` on.
* Further below, its terms cancel, and a row would take minutes. There the check uses `ζ(s) = χ(s)·ζ(1-s)`, where
  `ζ(1-s)` is a sum of a few powers, and `χ(s-2) = -(1-s)(2-s)/(4π²)·χ(s)` gives a model of `χ` on a cell from that on the
  next one (`Mathri.Special.RiemannZeta.Chain`). The first, at `c = -26`, is compared with Euler and Maclaurin's formula,
  so that no enclosure of `Γ` is needed; `Mathri.Special.RiemannZeta.Ref` holds every sixth.
* The kernel multiplies polynomials as integers with the coefficients as digits (`Mathri.Special.RiemannZeta.Kron`).
* The kernel evaluates the formula on a cell as a polynomial with an error bound, in fixed point
  (`Mathri.Special.RiemannZeta.Diff`, `Cell`). The models carry the value at the centre and the divided difference
  apart, so that the trivial zeros and the singularity at the pole are divided out exactly.
* The rounding errors of the rows are bounded with the coefficients of each row.
* Below the table, the functional equation gives the sign and a lower bound of the magnitude
  (`Mathri.Special.RiemannZeta.Reflect`).

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_riemann_zeta.c` compares with MPFR's `mpfr_zeta`, scalar and SPMD, over the main range, beside every end of a
cell and every even integer, near the pole and near 0, and checks the zeros, the signs of the infinities and the special
inputs (`tools/check_ext.py`).
