# `mathri_jincpif_*`, `mathri_jincpi_*`: `2·J₁(πx)/(πx)`

`jincpi(x) = 2·J₁(πx)/(πx)`, and `1` at `0`, with `J₁` the Bessel function of the first kind (docs/besselj.md): what
`sin(πx)/(πx)` is to a slit, this is to a disc. It is the Fourier transform of a uniform disc of diameter 1 and mass 1, and its square is the Airy
pattern of a round aperture. Other libraries scale it otherwise: `J₁(x)/x`, with `1/2` at `0`, is also called `jinc`. It is
even, at most 1 in magnitude, and has its first zero at `x ≈ 1.2197`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_jincpif` | [-π/2, π/2] | 52.1 / 14.3 | 52.2 / 14.3 | 52.1 / 14.3 | 52.2 / 14.3 |
| | All (log-uniform) | 39.8 / 24.7 | 39.6 / 24.7 | 39.5 / 24.7 | 39.4 / 24.7 |
| `mathri_jincpif_p0` | [-π/2, π/2] | 71.3 / 11.8<br>(77.7 / 13.4) | 150 / 152<br>(157 / 157) | 150 / 152<br>(157 / 157) | 150 / 152<br>(157 / 158) |
| | All (log-uniform) | 86.6 / 22.4<br>(91.8 / 23.6) | 164 / 163<br>(169 / 168) | 164 / 163<br>(169 / 168) | 163 / 163<br>(169 / 168) |
| `mathri_jincpif_p0_x4` | [-π/2, π/2] | 102 / 12.3<br>(107 / 13.8) | 178 / 45.5<br>(187 / 47.6) | 178 / 45.5<br>(187 / 47.5) | 178 / 45.4<br>(187 / 47.5) |
| | All (log-uniform) | 111 / 18.0<br>(126 / 21.2) | 204 / 52.0<br>(214 / 54.7) | 204 / 52.0<br>(214 / 54.8) | 204 / 51.9<br>(215 / 54.8) |
| `mathri_jincpif_p0_x8` | [-π/2, π/2] | 151 / 13.4<br>(158 / 13.4) | 240 / 28.7<br>(252 / 30.0) | 241 / 28.7<br>(251 / 30.0) | 240 / 28.6<br>(251 / 30.0) |
| | All (log-uniform) | 194 / 18.6<br>(214 / 20.3) | 286 / 34.5<br>(318 / 38.3) | 286 / 34.4<br>(318 / 38.5) | 286 / 34.4<br>(318 / 38.3) |
| `mathri_jincpif_p0_x16` | [-π/2, π/2] | 214 / 11.4<br>(244 / 13.1) | 322 / 19.6<br>(353 / 21.5) | 323 / 19.5<br>(352 / 21.5) | 321 / 19.5<br>(352 / 21.5) |
| | All (log-uniform) | 297 / 16.7<br>(343 / 19.6) | 403 / 24.6<br>(451 / 27.6) | 402 / 24.6<br>(451 / 27.5) | 402 / 24.6<br>(451 / 27.7) |
| pxfm `f_jincpi` | [-π/2, π/2] | 117 / 47.9 | 118 / 48.0 | 117 / 48.0 | 117 / 47.8 |
| | All (log-uniform) | 46.9 / 28.3 | 47.0 / 28.5 | 47.1 / 28.6 | 46.8 / 28.7 |
| `mathri_jincpi_p0` | [-π/2, π/2] | 72.7 / 16.9<br>(92.4 / 27.0) | 151 / 153<br>(172 / 177) | 151 / 153<br>(172 / 177) | 151 / 153<br>(172 / 177) |
| | All (log-uniform) | 99.8 / 31.9<br>(122 / 50.0) | 183 / 184<br>(206 / 206) | 183 / 184<br>(205 / 206) | 183 / 184<br>(206 / 206) |
| `mathri_jincpi_p0_x2` | [-π/2, π/2] | 90.3 / 17.2<br>(104 / 24.0) | 174 / 90.2<br>(187 / 96.7) | 173 / 89.9<br>(187 / 96.6) | 173 / 89.3<br>(187 / 96.5) |
| | All (log-uniform) | 121 / 35.2<br>(146 / 51.7) | 207 / 107<br>(236 / 120) | 207 / 107<br>(235 / 120) | 207 / 107<br>(235 / 120) |
| `mathri_jincpi_p0_x4` | [-π/2, π/2] | 133 / 17.7<br>(157 / 23.6) | 224 / 53.8<br>(240 / 59.0) | 224 / 53.8<br>(241 / 58.8) | 224 / 53.8<br>(240 / 59.0) |
| | All (log-uniform) | 209 / 36.5<br>(284 / 55.7) | 299 / 72.6<br>(372 / 91.3) | 299 / 72.7<br>(373 / 91.3) | 299 / 72.8<br>(372 / 91.3) |
| `mathri_jincpi_p0_x8` | [-π/2, π/2] | 173 / 16.8<br>(219 / 23.0) | 276 / 33.3<br>(347 / 42.4) | 276 / 33.5<br>(346 / 42.3) | 276 / 33.4<br>(346 / 42.4) |
| | All (log-uniform) | 351 / 38.9<br>(508 / 57.3) | 450 / 54.8<br>(636 / 78.4) | 447 / 54.8<br>(635 / 78.4) | 448 / 54.9<br>(636 / 78.5) |

## What it promises

`mathri_jincpif_p0` and `mathri_jincpi_p0` are within an ulp at every finite `x`, next to the zeros and at the largest `x` too, subnormal
results included, with FMA and without, and with no axiom but Lean's three (`Mathri/Special/Jincpi/F32/P0/Gen.lean`, `Mathri/Special/Jincpi/F64/P0/Gen.lean`). `±0` give 1, `±∞` give `+0`, NaN gives NaN. A value that
rounds to a zero may have either sign.

In binary64 the result is subnormal from `x ≈ 2^680` on and rounds to 0 a little beyond `2^715`.

There is no `_cr` or `_in` version: the hard cases have not been searched.

## The binary32 program

`Mathri/Special/Jincpi/F32/Fn.lean`, in binary64, for `a = |x|`, no less than `2^-30`, below which the value is 1 to far more than
binary32 can tell. With `q = (2/π)/a` it is `J₁(πa)·q`, rounded once, and `J₁(πa)` comes from the table and the constants of `j1f`:

    a < 31/4     the row of πa, a polynomial in z = πa - c about its centre c
    a ≥ 31/4     an amplitude times the sine of the distance from the nearest zero, by polynomials in 16/(πa) = 8q

For `z`, `π` is split into `P₁` of 27 bits and `P₂`: `a·P₁` is exact, its difference to `c` nearly so, and `a·P₂` is added at the end. Next to a
zero of the function that leaves `z` a relative error of about `2^-51`.

For the far path, `πa` modulo `π` is `π` times `a` modulo 1: a sum with `2^31` and a shift give it exactly as a 64-bit integer,
without the tables that `j1f` needs. From `2^24` on every `a` is an even integer, and the integer is the same for all.

### The proof

* The rows are those of `j1f`, checked again with the rows a little wider, and with a lower bound of `|J₁|` against the error of `z`
  (`Mathri/Special/Jincpi/F32/Row.lean`, `Cert/Row.lean`).
* The far path is a case of the theorem for `j1f` (`far_core`), which needs the distance of `πa` from the zeros of its leading form
  (`Mathri/Special/Jincpi/F32/Dist.lean`). Below 1024 the two binary32 numbers around each zero are checked (`Cert/Dist.lean`). From there on `a` is
  `n + 1/4`, where the phase `φ ≈ 3/(8πa)` alone is the distance, or a multiple of its last place away from it, which is more than `φ`.

### Tests

`tests/ext_jincpi.c` compares with MPFR in the four rounding modes, scalar and SPMD (`tools/check_ext.py`).

## The binary64 program

`Mathri/Special/Jincpi/F64/Fn.lean`, for `a = |x|`:

    a < 2^-28      1, chosen by a select
    a < 255/16     a row of a table: J₁(πa) about a centre, as a pair, times (2/π)/a
    a ≥ 255/16     (2√2/π²)·a^(-3/2)·β·sin(πa + φ + 7π/4), a function of its own

**Rows.** The table has 128 rows of 16 words (16 KB), one for each multiple of `1/8`, and the addition of a constant to `a` gives the number of the nearest. The rows
are in `a`, not in `πa`, so that `z = a - c` is exact. Where the function has a zero in the row, `c` is the binary64 next to it. The quotient `(2/π)/a` is a pair
as well, and the product is rounded once.

**Far path.** The modulus `β` and the phase `φ` are those of `J₁` (docs/besselj.md) for `πa`, as polynomials in `1/a`, and so are the table of `sin` and `cos` at the
multiples of `π/128` and the path next to the zeros. What differs is the reduction: `128a` modulo 256 is a shift of the significand, exact, and 0 for the
largest `a`. The root and the division are taken of `B` in `a = B·4^k`, `1 ≤ B < 4`; the result is scaled by `2^-3k` in two steps, the second of which rounds the subnormal ones.

Within half a step of a multiple of `π` in `πa + 7π/4` (by a branch) another function goes on, with the fraction of `a` and `φ` in pairs.

### The proof

* The rows are checked as those of `j1` are (`Row.lean`, `Cert/Row.lean`), and so is that `|J₁(πa)| ≥ 2^-200` at every `a` of a row (`Cert/Low.lean`), without which the
  tiny errors of the product could not be counted in ulps (`RowOut.lean`).
* The far path needs a lower bound of the distance of every `a` from the zeros of the asymptotic form (`Near.lean`): below
  `2^25` from the descent for blocks of consecutive numbers (docs/besselj.md), beyond from the grid, as the zeros are `n + 1/4 - φ/π` with a small `φ`.
* `Range.lean` joins the ranges.

### Tests

`tests/ext_jincpi.c` compares with MPFR in the four rounding modes, scalar and SPMD: everywhere, at the ends of the rows and of the ranges, 16 binary64 numbers on each side of
zeros up to `2^47`, at `n + 1/4`, at every power of 2 from `2^52` to `2^715`, and where the result is subnormal.
