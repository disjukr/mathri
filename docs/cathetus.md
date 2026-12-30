# `mathri_cathetusf_*` and `mathri_cathetus_*`: `cathetus(x, y) = √(x² - y²)`

The other leg of a right triangle with hypotenuse `x` and leg `y`. It is defined for `|y| ≤ |x|` and is at most `|x|`,
so it never overflows. `|x| = |y|` gives `+0`; `x = ±∞` with a finite `y` gives `+∞`; a NaN, an infinite `y`
(`cathetus(∞, ∞)` too) or `|y| > |x|` gives NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_cathetusf` | [-1, 1]², |y| ≤ |x| | 28.0 / 5.0 | 28.0 / 5.0 | 28.0 / 5.0 | 28.0 / 5.0 |
| | All (log-uniform) | 28.0 / 5.0 | 28.0 / 5.0 | 28.0 / 5.0 | 28.0 / 5.0 |
| `mathri_cathetusf_cr` | [-1, 1]², |y| ≤ |x| | 32.0 / 5.0<br>(32.1 / 5.0) | 152 / 151<br>(151 / 150) | 154 / 153<br>(153 / 152) | 153 / 152<br>(152 / 151) |
| | All (log-uniform) | 32.0 / 5.0<br>(32.1 / 5.0) | 152 / 151<br>(151 / 150) | 154 / 153<br>(153 / 152) | 153 / 152<br>(152 / 151) |
| `mathri_cathetusf_cr_x4` | [-1, 1]², |y| ≤ |x| | 43.8 / 3.0<br>(43.7 / 3.0) | 155 / 38.6<br>(154 / 38.6) | 154 / 38.6<br>(154 / 38.6) | 155 / 38.8<br>(155 / 38.9) |
| | All (log-uniform) | 43.8 / 3.0<br>(43.7 / 3.0) | 155 / 38.6<br>(154 / 38.6) | 154 / 38.6<br>(154 / 38.6) | 155 / 38.8<br>(155 / 38.8) |
| `mathri_cathetusf_cr_x8` | [-1, 1]², |y| ≤ |x| | 77.4 / 3.3<br>(77.4 / 3.3) | 212 / 25.1<br>(212 / 25.2) | 213 / 25.3<br>(213 / 25.3) | 222 / 26.4<br>(223 / 26.3) |
| | All (log-uniform) | 77.4 / 3.3<br>(77.4 / 3.3) | 212 / 25.1<br>(212 / 25.2) | 214 / 25.3<br>(213 / 25.3) | 223 / 26.3<br>(223 / 26.3) |
| `mathri_cathetusf_cr_x16` | [-1, 1]², |y| ≤ |x| | 85.5 / 4.0<br>(85.3 / 4.0) | 234 / 14.3<br>(234 / 14.4) | 234 / 14.4<br>(235 / 14.3) | 245 / 14.8<br>(246 / 14.8) |
| | All (log-uniform) | 85.5 / 4.0<br>(85.3 / 4.1) | 233 / 14.4<br>(234 / 14.4) | 234 / 14.4<br>(235 / 14.4) | 243 / 14.7<br>(243 / 14.7) |
| `mathri_cathetusf_in` | [-1, 1]², |y| ≤ |x| | 49.1 / 10.1<br>(49.1 / 10.0) | 137 / 137<br>(136 / 136) | 137 / 137<br>(136 / 136) | 137 / 137<br>(136 / 136) |
| | All (log-uniform) | 49.1 / 9.9<br>(49.1 / 10.0) | 137 / 137<br>(136 / 136) | 137 / 137<br>(136 / 136) | 137 / 137<br>(136 / 136) |
| `mathri_cathetusf_in_x4` | [-1, 1]², |y| ≤ |x| | 65.5 / 4.8<br>(65.4 / 4.8) | 154 / 39.3<br>(154 / 39.3) | 154 / 39.3<br>(154 / 39.3) | 154 / 39.3<br>(154 / 39.3) |
| | All (log-uniform) | 65.4 / 4.8<br>(65.4 / 4.8) | 154 / 39.3<br>(154 / 39.3) | 154 / 39.3<br>(154 / 39.3) | 154 / 39.3<br>(154 / 39.3) |
| `mathri_cathetusf_in_x8` | [-1, 1]², |y| ≤ |x| | 101 / 5.4<br>(102 / 5.4) | 187 / 23.4<br>(187 / 23.3) | 187 / 23.4<br>(187 / 23.4) | 187 / 23.4<br>(187 / 23.4) |
| | All (log-uniform) | 101 / 5.4<br>(101 / 5.4) | 187 / 23.4<br>(187 / 23.4) | 187 / 23.4<br>(187 / 23.4) | 187 / 23.4<br>(187 / 23.3) |
| `mathri_cathetusf_in_x16` | [-1, 1]², |y| ≤ |x| | 110 / 5.3<br>(110 / 5.3) | 205 / 12.5<br>(205 / 12.5) | 206 / 12.5<br>(205 / 12.5) | 204 / 12.5<br>(205 / 12.5) |
| | All (log-uniform) | 110 / 5.3<br>(110 / 5.3) | 205 / 12.5<br>(204 / 12.5) | 206 / 12.5<br>(205 / 12.5) | 206 / 12.5<br>(205 / 12.5) |
| pxfm `f_cathetus` | [-1, 1]², |y| ≤ |x| | 48.6 / 6.7 | 48.6 / 6.6 | 48.6 / 6.6 | 48.7 / 6.6 |
| | All (log-uniform) | 81.6 / 26.1 | 77.1 / 54.1 | 102 / 69.4 | 77.3 / 55.2 |
| `mathri_cathetus_p0` | [-1, 1]², |y| ≤ |x| | 36.6 / 4.0<br>(52.7 / 7.8) | 120 / 117<br>(132 / 132) | 118 / 116<br>(132 / 132) | 117 / 117<br>(132 / 132) |
| | All (log-uniform) | 60.4 / 17.1<br>(78.0 / 19.1) | 140 / 141<br>(157 / 157) | 139 / 140<br>(157 / 157) | 137 / 139<br>(157 / 157) |
| `mathri_cathetus_p0_x2` | [-1, 1]², |y| ≤ |x| | 36.9 / 3.0<br>(45.9 / 5.4) | 124 / 61.7<br>(128 / 64.8) | 120 / 60.0<br>(128 / 64.7) | 118 / 59.3<br>(128 / 64.7) |
| | All (log-uniform) | 95.5 / 22.8<br>(112 / 25.1) | 178 / 89.8<br>(193 / 97.4) | 175 / 88.6<br>(193 / 97.3) | 173 / 88.0<br>(193 / 97.4) |
| `mathri_cathetus_p0_x4` | [-1, 1]², |y| ≤ |x| | 56.6 / 3.4<br>(69.7 / 5.4) | 151 / 35.5<br>(163 / 37.6) | 151 / 34.8<br>(163 / 37.5) | 151 / 34.5<br>(163 / 37.5) |
| | All (log-uniform) | 148 / 21.0<br>(164 / 23.3) | 232 / 56.5<br>(252 / 60.0) | 232 / 55.8<br>(252 / 59.9) | 232 / 55.5<br>(251 / 60.0) |
| `mathri_cathetus_p0_x8` | [-1, 1]², |y| ≤ |x| | 60.3 / 3.2<br>(80.2 / 5.1) | 165 / 19.9<br>(181 / 21.5) | 166 / 19.6<br>(181 / 21.4) | 166 / 19.2<br>(181 / 21.4) |
| | All (log-uniform) | 194 / 20.4<br>(222 / 24.1) | 313 / 38.4<br>(350 / 42.4) | 312 / 38.0<br>(349 / 42.3) | 312 / 37.9<br>(349 / 42.7) |

## The programs

Neither has an axiom (`Mathri/Special/Cathetus`). The difficulty is the cancellation when `|y|` is close to `|x|`.

* **binary32** (`_cr`) takes both magnitudes to binary64, where the squares are exact, so `x² - y²` is rounded once and
  `√` once. The result is within `1.5·2⁻⁵³` of the true root, which decides the rounding to binary32 unless its low bits
  are those of a midpoint between two binary32 values. Then, in a cold path, the sign of `x² - y² - m²` is computed
  exactly for that midpoint `m`, as in `hypotf`. One program, without FMA, serves every target.
* **binary32** (`_in`, and `_cr` in RD, RU and RZ) takes the `_cr` result `c`, the float nearest the root `h`, and
  finds the side of `h` from the exact sign of `x² - y² - c²`: with `s` the rounded `x² - y²` and `sl` its exact error,
  it is the sign of `(s - c²) + sl`, whose first difference is exact. The ends are `c` and its neighbour on that side
  (`Mathri/Special/Cathetus/F32/IN`).
* **binary64** (`_p0`, within one ulp) writes `x² - y² = (x - y)(x + y)`. With `a = |x| > b = |y|`, both factors are split
  without error, `s + sl = a - b` and `t + tl = a + b`, and `s·t + (s·tl + sl·t)` is within `2⁻¹⁰¹` of the product,
  relatively, so that its square root is within one ulp. With FMA this is two FMA operations; without, `s·t` takes
  Dekker's product. One test sends `a` outside `[2⁻³⁰⁰, 2³⁰⁰)` and every special input to a cold path, which scales by
  `2^±700` (replacing `b` by 0 when it is more than 60 binades below `a`, where it does not count) and is also right for
  subnormal results.

No correctly rounded binary64 program has been written. Since the function is algebraic, one would need no search of hard
cases: the side of a midpoint can be decided in integers, as in `hypot`.

## Proofs

`Mathri.Special.Cathetus.F32.cathF_spec`, `Mathri.Special.Cathetus.F32.inF_spec` (the strict enclosure) and
`Mathri.Special.Cathetus.F64.cathF_spec`, on every input. They share
`Mathri/Special/F64/RootFaithful.lean` (the root of a radicand with a relative error below `2⁻¹⁰⁰` is within one ulp),
`Mathri/Special/F64/RootScale.lean` (scaling, and the exact difference) and `Mathri/Special/F32/RootRound.lean`.

## Tests

`tests/ext_cathetus.c` compares with MPFR (`x² - y²` formed with one rounding) on random inputs of every magnitude, on
inputs with `|y|` a few ulps below `|x|`, at the edges of the ranges and, for binary32, on Pythagorean triples
(`tools/check_ext.py`).

## Conventions

The name is pxfm's. `cathetus(x, y)` takes the hypotenuse first. Where `|y| > |x|` the result is NaN.
