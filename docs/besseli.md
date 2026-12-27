# `i0f`, `i1f`

The modified Bessel functions of the first kind `I₀(x) = Σ (x/2)^(2k)/k!²` and
`I₁(x) = Σ (x/2)^(2k+1)/(k!·(k+1)!)`, in binary32. `I₀` is even and at least 1, `I₁` is odd. From
`|x| ≈ 91.9` on (the words `0x42b7cd32` and `0x42b7d002`) they are at least `2^128` and the functions return
`+∞` (`I₀`) or `±∞` (`I₁`). `±∞` give the same limits, NaN gives NaN, `mathri_i1f` returns `±0` on `±0`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_bessel_I0` | [-π/2, π/2] | 137 / 39.5 | 137 / 39.2 | 137 / 39.2 | 136 / 39.2 |
| | All (log-uniform) | 44.8 / 30.8 | 45.2 / 30.7 | 45.2 / 30.7 | 45.1 / 30.7 |
| Cephes `i0f` | [-π/2, π/2] | 142 / 49.6 | 141 / 49.6 | 142 / 50.0 | 141 / 48.6 |
| | All (log-uniform) | 133 / 45.1 | 133 / 43.6 | 133 / 43.2 | 133 / 42.9 |
| pxfm `f_i0f` | [-π/2, π/2] | 50.1 / 16.8 | 50.0 / 16.7 | 50.0 / 16.7 | 50.2 / 16.8 |
| | All (log-uniform) | 25.7 / 19.5 | 25.7 / 19.6 | 25.7 / 19.5 | 25.7 / 19.6 |
| `mathri_i0f_cr` | [-π/2, π/2] | 52.9 / 7.0<br>(75.6 / 9.0) | 174 / 174<br>(196 / 196) | 174 / 175<br>(197 / 199) | 175 / 174<br>(198 / 197) |
| | All (log-uniform) | 24.4 / 19.2<br>(26.3 / 19.5) | 146 / 144<br>(149 / 146) | 146 / 144<br>(148 / 147) | 148 / 145<br>(150 / 148) |
| `mathri_i0f_cr_x4` | [-π/2, π/2] | 62.8 / 5.2<br>(86.5 / 7.6) | 166 / 41.8<br>(192 / 49.8) | 167 / 42.5<br>(192 / 49.5) | 167 / 43.0<br>(193 / 49.2) |
| | All (log-uniform) | 75.2 / 9.9<br>(88.0 / 11.6) | 169 / 42.7<br>(182 / 46.1) | 169 / 42.8<br>(182 / 46.0) | 170 / 42.6<br>(183 / 45.8) |
| `mathri_i0f_cr_x8` | [-π/2, π/2] | 91.4 / 5.1<br>(118 / 7.1) | 203 / 24.1<br>(237 / 28.2) | 204 / 24.3<br>(241 / 28.7) | 214 / 25.4<br>(247 / 29.3) |
| | All (log-uniform) | 136 / 10.5<br>(160 / 12.5) | 243 / 29.1<br>(270 / 32.3) | 244 / 29.1<br>(271 / 32.4) | 254 / 30.2<br>(280 / 33.5) |
| `mathri_i0f_cr_x16` | [-π/2, π/2] | 108 / 5.3<br>(138 / 7.4) | 245 / 14.6<br>(289 / 17.3) | 246 / 14.8<br>(289 / 17.4) | 256 / 15.2<br>(299 / 17.8) |
| | All (log-uniform) | 190 / 10.2<br>(253 / 13.6) | 323 / 19.5<br>(387 / 23.5) | 323 / 19.6<br>(389 / 23.6) | 335 / 20.1<br>(399 / 24.0) |
| `mathri_i0f_p0` | [-π/2, π/2] | 42.6 / 5.0<br>(59.7 / 6.2) | 124 / 123<br>(143 / 143) | 124 / 123<br>(143 / 143) | 127 / 124<br>(143 / 143) |
| | All (log-uniform) | 34.8 / 17.7<br>(42.7 / 18.4) | 123 / 121<br>(133 / 131) | 123 / 121<br>(133 / 132) | 123 / 121<br>(133 / 132) |
| `mathri_i0f_p0_x4` | [-π/2, π/2] | 47.2 / 2.6<br>(65.3 / 4.1) | 128 / 32.8<br>(146 / 37.2) | 131 / 32.9<br>(146 / 37.1) | 129 / 32.8<br>(146 / 37.1) |
| | All (log-uniform) | 63.8 / 6.1<br>(85.5 / 8.5) | 147 / 37.2<br>(167 / 42.7) | 147 / 37.2<br>(167 / 42.7) | 147 / 37.2<br>(167 / 42.7) |
| `mathri_i0f_p0_x8` | [-π/2, π/2] | 68.5 / 2.9<br>(89.1 / 4.2) | 158 / 18.3<br>(184 / 22.2) | 159 / 18.5<br>(183 / 22.3) | 158 / 18.5<br>(183 / 22.3) |
| | All (log-uniform) | 102 / 6.3<br>(134 / 8.9) | 194 / 23.1<br>(228 / 27.9) | 194 / 23.2<br>(228 / 28.1) | 194 / 23.1<br>(229 / 27.9) |
| `mathri_i0f_p0_x16` | [-π/2, π/2] | 73.1 / 3.0<br>(99.0 / 3.7) | 185 / 11.0<br>(196 / 12.2) | 185 / 11.0<br>(196 / 12.2) | 185 / 11.0<br>(197 / 12.2) |
| | All (log-uniform) | 148 / 7.4<br>(200 / 9.9) | 253 / 15.3<br>(297 / 18.4) | 253 / 15.3<br>(297 / 18.4) | 253 / 15.3<br>(297 / 18.4) |
| GSL `gsl_sf_bessel_I1` | [-π/2, π/2] | 109 / 34.8 | 109 / 34.7 | 109 / 34.8 | 109 / 34.7 |
| | All (log-uniform) | 45.3 / 33.4 | 44.8 / 32.3 | 45.0 / 32.4 | 45.2 / 32.6 |
| Cephes `i1f` | [-π/2, π/2] | 120 / 49.2 | 121 / 48.4 | 121 / 49.3 | 121 / 48.4 |
| | All (log-uniform) | 126 / 42.6 | 126 / 43.2 | 127 / 42.8 | 126 / 42.5 |
| pxfm `f_i1f` | [-π/2, π/2] | 52.5 / 8.0 | 52.5 / 8.0 | 52.5 / 8.0 | 52.5 / 8.1 |
| | All (log-uniform) | 31.1 / 19.8 | 31.1 / 19.8 | 31.1 / 19.8 | 31.6 / 19.8 |
| `mathri_i1f_cr` | [-π/2, π/2] | 52.6 / 7.0<br>(73.9 / 8.1) | 174 / 174<br>(195 / 196) | 175 / 176<br>(196 / 196) | 188 / 188<br>(208 / 209) |
| | All (log-uniform) | 31.6 / 19.2<br>(34.6 / 19.5) | 153 / 152<br>(156 / 155) | 153 / 153<br>(156 / 156) | 165 / 163<br>(168 / 167) |
| `mathri_i1f_cr_x4` | [-π/2, π/2] | 67.4 / 5.8<br>(88.9 / 7.8) | 172 / 43.8<br>(195 / 49.4) | 171 / 43.9<br>(195 / 49.9) | 174 / 43.7<br>(195 / 50.6) |
| | All (log-uniform) | 76.0 / 10.7<br>(87.8 / 12.4) | 171 / 43.9<br>(183 / 47.0) | 171 / 44.0<br>(183 / 47.0) | 172 / 43.7<br>(184 / 46.4) |
| `mathri_i1f_cr_x8` | [-π/2, π/2] | 94.5 / 5.8<br>(117 / 7.3) | 219 / 25.9<br>(235 / 28.0) | 220 / 26.1<br>(236 / 28.1) | 230 / 27.2<br>(246 / 29.0) |
| | All (log-uniform) | 138 / 11.0<br>(162 / 13.1) | 263 / 31.0<br>(278 / 33.3) | 261 / 31.1<br>(279 / 33.4) | 269 / 32.0<br>(289 / 34.6) |
| `mathri_i1f_cr_x16` | [-π/2, π/2] | 115 / 6.3<br>(149 / 7.8) | 268 / 16.3<br>(297 / 18.1) | 269 / 16.5<br>(298 / 18.2) | 281 / 16.9<br>(312 / 18.7) |
| | All (log-uniform) | 204 / 11.0<br>(258 / 14.0) | 344 / 20.9<br>(406 / 24.9) | 345 / 21.1<br>(407 / 24.9) | 355 / 21.5<br>(420 / 25.4) |
| `mathri_i1f_p0` | [-π/2, π/2] | 43.3 / 5.0<br>(58.1 / 6.0) | 122 / 122<br>(138 / 137) | 123 / 125<br>(139 / 138) | 123 / 123<br>(138 / 137) |
| | All (log-uniform) | 42.6 / 17.5<br>(52.7 / 18.2) | 123 / 125<br>(132 / 134) | 123 / 125<br>(132 / 134) | 123 / 123<br>(132 / 134) |
| `mathri_i1f_p0_x4` | [-π/2, π/2] | 49.4 / 3.0<br>(64.8 / 4.3) | 133 / 33.5<br>(152 / 38.3) | 133 / 33.5<br>(152 / 38.3) | 133 / 33.3<br>(151 / 38.2) |
| | All (log-uniform) | 66.2 / 6.8<br>(86.6 / 9.1) | 148 / 37.7<br>(169 / 42.8) | 148 / 37.7<br>(170 / 42.8) | 149 / 37.7<br>(169 / 42.9) |
| `mathri_i1f_p0_x8` | [-π/2, π/2] | 72.4 / 3.0<br>(90.2 / 4.2) | 165 / 19.1<br>(182 / 22.1) | 165 / 19.4<br>(182 / 22.0) | 164 / 19.4<br>(182 / 21.9) |
| | All (log-uniform) | 106 / 6.6<br>(136 / 9.3) | 196 / 23.3<br>(226 / 27.6) | 195 / 23.2<br>(226 / 27.6) | 195 / 23.2<br>(227 / 27.4) |
| `mathri_i1f_p0_x16` | [-π/2, π/2] | 79.1 / 3.7<br>(99.2 / 4.3) | 187 / 11.1<br>(197 / 12.0) | 186 / 11.0<br>(198 / 12.1) | 185 / 11.1<br>(197 / 12.1) |
| | All (log-uniform) | 152 / 7.7<br>(200 / 10.4) | 255 / 15.3<br>(297 / 18.3) | 255 / 15.4<br>(298 / 18.4) | 255 / 15.4<br>(298 / 18.3) |

## Accuracy

- `_p0`, with no axiom: within an ulp of the exact value.
- `_cr` and `_in`, under `Mathri.TMD.i0f_cell` and `Mathri.TMD.i1f_cell`. The directed modes of `_cr` come from
  `_in`.

There is no binary64 version: its range, up to `|x| ≈ 713`, would take hundreds of terms, with coefficients
below the smallest normal number and an error of many ulps.

## Programs

With `h = x/2` and `t = h²`, both exact in binary64, the series by Horner's scheme

    I₀(x) = Σ t^k/k!²            I₁(x) = h·Σ t^k/(k!·(k+1)!)

then one rounding to binary32. The number of terms depends on `|x|`:

| `\|x\| <`    | 2  | 8  | 16 | 32 | 64 | overflow |
|--------------|----|----|----|----|----|----------|
| `i0f`, `_p0` | 9  | 16 | 24 | 38 | 62 | 81       |
| `i1f`, `_p0` | 8  | 16 | 24 | 37 | 61 | 80       |
| `i0f`, `_cr` | 12 | 21 | 30 | 45 | 71 | 92       |
| `i1f`, `_cr` | 11 | 20 | 30 | 45 | 71 | 91       |

One chain serves every row (`Mathri.Special.BesselI.segIR`): a row enters it at the coefficient where its own polynomial
starts, and the tests are nested in it, the longest polynomial innermost. The value is that of a chain per row
(`segIR_eval`). A chain per row evaluates several of them where the lanes of a vector disagree, and takes a stack
frame past a page on 16 lanes.

The scheme is a chain, so the time grows with `|x|`. An asymptotic form for large `|x|`,
`e^x·p(1/x)/√x`, would be faster there, but needs an enclosure of the function that the series does not give.

`_cr` rounds, and `_in` takes the ends of, a binary64 in the cell of the function on the 25-bit grid
(binary32's values and their midpoints):

- `|x| < 2^-12`: `1 + 2^-40` for `I₀`, `h·(1 + 2^-28)` for `I₁`;
- the inputs the axioms list, and their negatives: the binary64 listed for the word of `x`, behind a perfect
  hash;
- otherwise the series.

## Proof

- **Rounding** (`Mathri.Special.BesselI.horn_err`). All the coefficients and `t` are positive, so nothing cancels:
  a step takes a relative error `ε` to at most `ε + 17/8·2^-53`, with an FMA or with a product and a sum. No
  interval certificate is needed.
- **Truncation** (`Mathri.Special.BesselI.ser_tail`). The first term left out, against a term `m` that is kept, grows with
  `t`, so its bound is needed at the end of the range only, a comparison of integers (`tailOK`). The later
  terms at least halve. What is left out is below `2^-30` (`_p0`) or `2^-50` (`_cr`) of the sum.
- **Overflow** (`BesOK.lo`, `BesOK.hi`). The functions are monotone on `x ≥ 0`. At the last finite input the
  polynomial, evaluated on rationals, stays below `2^128·(1 - 3·2^-24)`; at the next it is at least `2^128`.
- **Correct rounding** (`Mathri.Special.BesselI.bes_cell`). The kernel of `_cr` is within `2^-47` of the function,
  relatively, for `|x| < 8` and within `2^-45` from there on (`besK_err`), the margins of the axioms.

`tools/gen_besseli.py` writes the coefficients (`Mathri/Special/BesselI/F32/Data.lean`) and the exceptions
(`Mathri/Special/BesselI/F32/CR/Data.lean`); the proofs check each one.

## Axioms

`tools/tmd_besseli_cell.c` decides them with MPFR for every binary32 from `2^-12` to the overflow
threshold: 80 inputs of `I₀` and 81 of `I₁` lie within the margin of the grid. The two searches took about 5
minutes, side by side on the 4 CPUs of a cloud machine.

## Tests

`tests/ext_besseli.c` compares the public names with the series summed in MPFR (`tools/check_ext.py`), the
listed inputs included.
