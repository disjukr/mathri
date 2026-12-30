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
| `mathri_jincpif_p0` | [-π/2, π/2] | 71.5 / 11.9<br>(77.5 / 13.6) | 150 / 151<br>(160 / 161) | 150 / 151<br>(160 / 161) | 150 / 151<br>(160 / 161) |
| | All (log-uniform) | 87.6 / 21.5<br>(92.2 / 23.0) | 165 / 163<br>(171 / 170) | 165 / 163<br>(170 / 170) | 165 / 163<br>(171 / 170) |
| `mathri_jincpif_p0_x4` | [-π/2, π/2] | 100 / 12.2<br>(105 / 13.6) | 180 / 46.8<br>(184 / 47.5) | 180 / 46.2<br>(184 / 47.5) | 180 / 46.6<br>(185 / 47.6) |
| | All (log-uniform) | 112 / 17.4<br>(127 / 21.0) | 206 / 53.7<br>(220 / 56.7) | 206 / 53.8<br>(220 / 56.8) | 207 / 54.0<br>(220 / 56.8) |
| `mathri_jincpif_p0_x8` | [-π/2, π/2] | 147 / 12.8<br>(161 / 13.8) | 249 / 29.7<br>(253 / 30.1) | 248 / 29.7<br>(252 / 30.0) | 249 / 29.6<br>(252 / 30.0) |
| | All (log-uniform) | 190 / 16.7<br>(214 / 20.5) | 287 / 35.0<br>(318 / 38.9) | 287 / 35.0<br>(317 / 38.9) | 287 / 35.1<br>(318 / 39.0) |
| `mathri_jincpif_p0_x16` | [-π/2, π/2] | 222 / 11.8<br>(237 / 13.0) | 333 / 20.3<br>(336 / 20.4) | 333 / 20.4<br>(336 / 20.4) | 333 / 20.3<br>(337 / 20.4) |
| | All (log-uniform) | 300 / 16.5<br>(357 / 21.5) | 411 / 25.1<br>(470 / 28.8) | 410 / 25.2<br>(470 / 28.8) | 411 / 25.2<br>(470 / 28.8) |
| pxfm `f_jincpi` | [-π/2, π/2] | 117 / 47.9 | 118 / 48.0 | 117 / 48.0 | 117 / 47.8 |
| | All (log-uniform) | 46.9 / 28.3 | 47.0 / 28.5 | 47.1 / 28.6 | 46.8 / 28.7 |
| `mathri_jincpi_p0` | [-π/2, π/2] | 64.9 / 13.1<br>(88.4 / 26.7) | 151 / 150<br>(171 / 172) | 151 / 151<br>(171 / 172) | 151 / 151<br>(171 / 172) |
| | All (log-uniform) | 96.6 / 29.1<br>(117 / 48.8) | 180 / 180<br>(200 / 201) | 184 / 183<br>(203 / 204) | 180 / 180<br>(200 / 201) |
| `mathri_jincpi_p0_x2` | [-π/2, π/2] | 79.5 / 11.7<br>(93.1 / 19.6) | 162 / 81.9<br>(175 / 90.2) | 162 / 81.7<br>(175 / 90.3) | 162 / 81.6<br>(176 / 90.2) |
| | All (log-uniform) | 111 / 29.7<br>(137 / 46.5) | 199 / 102<br>(226 / 115) | 199 / 102<br>(226 / 115) | 198 / 102<br>(226 / 115) |
| `mathri_jincpi_p0_x4` | [-π/2, π/2] | 113 / 15.1<br>(137 / 18.1) | 199 / 47.2<br>(225 / 54.2) | 202 / 46.8<br>(224 / 54.3) | 199 / 46.9<br>(225 / 54.3) |
| | All (log-uniform) | 183 / 30.4<br>(257 / 49.4) | 274 / 66.3<br>(352 / 85.7) | 275 / 66.2<br>(352 / 85.7) | 275 / 66.2<br>(351 / 85.6) |
| `mathri_jincpi_p0_x8` | [-π/2, π/2] | 143 / 11.8<br>(182 / 17.1) | 251 / 30.2<br>(292 / 35.2) | 251 / 30.2<br>(293 / 35.2) | 251 / 30.1<br>(292 / 35.2) |
| | All (log-uniform) | 291 / 30.6<br>(437 / 49.0) | 401 / 49.1<br>(557 / 68.6) | 401 / 49.0<br>(557 / 68.7) | 402 / 49.0<br>(557 / 68.6) |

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
