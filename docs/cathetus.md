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
| `mathri_cathetusf_cr` | [-1, 1]², |y| ≤ |x| | 32.1 / 5.0<br>(32.1 / 5.0) | 152 / 152<br>(153 / 151) | 153 / 153<br>(153 / 153) | 152 / 152<br>(153 / 152) |
| | All (log-uniform) | 32.1 / 5.0<br>(32.1 / 5.0) | 152 / 151<br>(152 / 151) | 153 / 152<br>(154 / 153) | 152 / 152<br>(153 / 152) |
| `mathri_cathetusf_cr_x4` | [-1, 1]², |y| ≤ |x| | 43.5 / 3.0<br>(43.7 / 3.0) | 157 / 39.3<br>(157 / 39.3) | 157 / 39.3<br>(156 / 39.3) | 157 / 39.0<br>(157 / 39.2) |
| | All (log-uniform) | 43.4 / 3.0<br>(43.6 / 3.0) | 156 / 39.3<br>(157 / 39.3) | 157 / 39.3<br>(156 / 39.3) | 158 / 39.0<br>(159 / 39.3) |
| `mathri_cathetusf_cr_x8` | [-1, 1]², |y| ≤ |x| | 66.6 / 3.2<br>(66.4 / 3.2) | 202 / 23.8<br>(202 / 24.1) | 202 / 23.9<br>(203 / 24.1) | 210 / 25.2<br>(211 / 25.0) |
| | All (log-uniform) | 67.0 / 3.2<br>(66.8 / 3.2) | 201 / 24.1<br>(201 / 24.1) | 203 / 24.1<br>(202 / 24.0) | 211 / 25.1<br>(211 / 25.1) |
| `mathri_cathetusf_cr_x16` | [-1, 1]², |y| ≤ |x| | 74.2 / 4.0<br>(74.3 / 4.0) | 227 / 13.7<br>(227 / 13.8) | 228 / 13.7<br>(229 / 13.8) | 243 / 14.3<br>(244 / 14.4) |
| | All (log-uniform) | 74.3 / 3.9<br>(74.3 / 4.0) | 227 / 13.7<br>(227 / 13.9) | 229 / 13.6<br>(230 / 13.8) | 242 / 14.3<br>(243 / 14.6) |
| `mathri_cathetusf_in` | [-1, 1]², |y| ≤ |x| | 49.3 / 9.6<br>(49.3 / 9.6) | 136 / 136<br>(137 / 136) | 137 / 136<br>(137 / 136) | 137 / 136<br>(137 / 136) |
| | All (log-uniform) | 49.3 / 9.6<br>(49.3 / 9.5) | 137 / 136<br>(137 / 136) | 137 / 136<br>(137 / 136) | 137 / 136<br>(137 / 136) |
| `mathri_cathetusf_in_x4` | [-1, 1]², |y| ≤ |x| | 66.3 / 4.8<br>(66.3 / 4.8) | 155 / 39.5<br>(153 / 38.8) | 155 / 39.5<br>(155 / 38.8) | 155 / 39.5<br>(154 / 38.8) |
| | All (log-uniform) | 66.1 / 4.9<br>(66.0 / 4.9) | 155 / 39.1<br>(153 / 38.8) | 155 / 39.5<br>(153 / 38.8) | 155 / 39.5<br>(154 / 38.8) |
| `mathri_cathetusf_in_x8` | [-1, 1]², |y| ≤ |x| | 91.0 / 5.1<br>(91.1 / 5.1) | 174 / 22.7<br>(174 / 22.4) | 174 / 22.5<br>(174 / 22.4) | 174 / 22.5<br>(174 / 22.3) |
| | All (log-uniform) | 91.0 / 5.1<br>(91.0 / 5.1) | 174 / 22.8<br>(174 / 22.5) | 174 / 22.5<br>(174 / 22.6) | 174 / 22.6<br>(174 / 22.7) |
| `mathri_cathetusf_in_x16` | [-1, 1]², |y| ≤ |x| | 109 / 5.4<br>(109 / 5.4) | 209 / 12.8<br>(210 / 12.8) | 208 / 12.8<br>(210 / 12.9) | 209 / 12.8<br>(209 / 12.8) |
| | All (log-uniform) | 109 / 5.4<br>(109 / 5.4) | 209 / 12.8<br>(208 / 12.9) | 208 / 12.8<br>(210 / 12.8) | 209 / 12.8<br>(210 / 12.9) |
| pxfm `f_cathetus` | [-1, 1]², |y| ≤ |x| | 48.6 / 6.7 | 48.6 / 6.6 | 48.6 / 6.6 | 48.7 / 6.6 |
| | All (log-uniform) | 81.6 / 26.1 | 77.1 / 54.1 | 102 / 69.4 | 77.3 / 55.2 |
| `mathri_cathetus_p0` | [-1, 1]², |y| ≤ |x| | 36.4 / 4.0<br>(52.7 / 7.8) | 118 / 117<br>(135 / 137) | 119 / 119<br>(134 / 134) | 117 / 116<br>(134 / 135) |
| | All (log-uniform) | 60.3 / 18.6<br>(78.0 / 21.4) | 141 / 140<br>(157 / 158) | 142 / 143<br>(155 / 157) | 140 / 140<br>(155 / 159) |
| `mathri_cathetus_p0_x2` | [-1, 1]², |y| ≤ |x| | 36.9 / 3.0<br>(46.0 / 5.4) | 118 / 58.7<br>(132 / 64.9) | 120 / 59.7<br>(129 / 64.1) | 118 / 58.7<br>(130 / 64.3) |
| | All (log-uniform) | 95.3 / 23.4<br>(112 / 25.9) | 174 / 87.0<br>(197 / 96.6) | 177 / 87.3<br>(194 / 96.5) | 173 / 87.0<br>(194 / 96.4) |
| `mathri_cathetus_p0_x4` | [-1, 1]², |y| ≤ |x| | 57.7 / 3.4<br>(70.0 / 5.4) | 151 / 34.6<br>(165 / 38.3) | 151 / 35.2<br>(165 / 38.3) | 151 / 34.6<br>(165 / 38.1) |
| | All (log-uniform) | 132 / 21.7<br>(152 / 24.7) | 234 / 55.9<br>(254 / 60.8) | 234 / 56.8<br>(253 / 60.6) | 234 / 56.1<br>(254 / 60.6) |
| `mathri_cathetus_p0_x8` | [-1, 1]², |y| ≤ |x| | 60.6 / 3.7<br>(80.2 / 5.3) | 162 / 19.4<br>(185 / 22.1) | 163 / 19.5<br>(184 / 22.1) | 163 / 19.3<br>(184 / 22.1) |
| | All (log-uniform) | 194 / 22.5<br>(206 / 23.9) | 322 / 39.6<br>(345 / 42.8) | 322 / 39.8<br>(345 / 42.4) | 321 / 39.5<br>(345 / 42.6) |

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
