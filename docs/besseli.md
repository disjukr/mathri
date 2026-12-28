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
| `mathri_i0f_cr` | [-π/2, π/2] | 52.9 / 7.0<br>(75.7 / 8.4) | 173 / 174<br>(196 / 196) | 174 / 175<br>(197 / 199) | 175 / 174<br>(198 / 197) |
| | All (log-uniform) | 24.4 / 19.1<br>(26.2 / 19.4) | 146 / 144<br>(149 / 147) | 146 / 144<br>(149 / 147) | 148 / 146<br>(151 / 148) |
| `mathri_i0f_cr_x4` | [-π/2, π/2] | 62.9 / 5.2<br>(86.8 / 7.6) | 167 / 42.3<br>(192 / 49.2) | 166 / 42.4<br>(192 / 49.7) | 168 / 42.6<br>(193 / 49.4) |
| | All (log-uniform) | 75.2 / 9.9<br>(87.9 / 11.4) | 169 / 42.7<br>(182 / 45.8) | 169 / 42.6<br>(182 / 46.0) | 170 / 42.7<br>(183 / 45.7) |
| `mathri_i0f_cr_x8` | [-π/2, π/2] | 91.5 / 5.1<br>(117 / 7.1) | 203 / 24.2<br>(238 / 28.3) | 205 / 24.3<br>(238 / 28.3) | 214 / 25.3<br>(247 / 29.5) |
| | All (log-uniform) | 135 / 10.3<br>(160 / 12.5) | 243 / 29.0<br>(269 / 32.2) | 244 / 29.2<br>(271 / 32.3) | 255 / 30.3<br>(281 / 33.5) |
| `mathri_i0f_cr_x16` | [-π/2, π/2] | 105 / 5.2<br>(138 / 7.3) | 245 / 14.7<br>(288 / 17.2) | 246 / 14.8<br>(290 / 17.5) | 257 / 15.3<br>(299 / 17.9) |
| | All (log-uniform) | 191 / 10.2<br>(254 / 13.6) | 322 / 19.5<br>(388 / 23.5) | 323 / 19.6<br>(390 / 23.7) | 334 / 20.1<br>(399 / 24.0) |
| `mathri_i0f_p0` | [-π/2, π/2] | 42.6 / 5.0<br>(59.6 / 6.2) | 55.4 / 9.0<br>(71.6 / 9.1) | 55.4 / 9.0<br>(71.7 / 9.1) | 55.4 / 9.0<br>(71.5 / 9.1) |
| | All (log-uniform) | 34.7 / 17.8<br>(43.0 / 18.4) | 41.2 / 20.4<br>(49.1 / 20.8) | 41.0 / 20.4<br>(49.4 / 20.7) | 40.7 / 20.4<br>(49.2 / 20.8) |
| `mathri_i0f_p0_x4` | [-π/2, π/2] | 47.2 / 2.6<br>(65.3 / 4.1) | 61.2 / 5.2<br>(78.3 / 7.0) | 61.2 / 5.2<br>(78.3 / 7.0) | 61.1 / 5.1<br>(78.5 / 7.0) |
| | All (log-uniform) | 63.8 / 6.2<br>(85.4 / 8.5) | 76.0 / 8.5<br>(98.2 / 11.3) | 76.1 / 8.5<br>(98.3 / 11.3) | 76.1 / 8.5<br>(98.3 / 11.3) |
| `mathri_i0f_p0_x8` | [-π/2, π/2] | 68.4 / 2.9<br>(88.9 / 4.2) | 103 / 5.9<br>(124 / 7.3) | 103 / 5.8<br>(124 / 7.3) | 103 / 5.8<br>(124 / 7.3) |
| | All (log-uniform) | 101 / 6.3<br>(133 / 8.9) | 134 / 9.6<br>(166 / 12.2) | 134 / 9.5<br>(166 / 12.2) | 134 / 9.5<br>(166 / 12.2) |
| `mathri_i0f_p0_x16` | [-π/2, π/2] | 73.5 / 3.1<br>(101 / 3.8) | 122 / 5.3<br>(145 / 6.4) | 121 / 5.3<br>(145 / 6.5) | 122 / 5.3<br>(145 / 6.6) |
| | All (log-uniform) | 151 / 7.5<br>(199 / 9.8) | 190 / 9.8<br>(241 / 12.7) | 190 / 9.8<br>(241 / 12.7) | 190 / 9.9<br>(240 / 12.7) |
| GSL `gsl_sf_bessel_I1` | [-π/2, π/2] | 109 / 34.8 | 109 / 34.7 | 109 / 34.8 | 109 / 34.7 |
| | All (log-uniform) | 45.3 / 33.4 | 44.8 / 32.3 | 45.0 / 32.4 | 45.2 / 32.6 |
| Cephes `i1f` | [-π/2, π/2] | 120 / 49.2 | 121 / 48.4 | 121 / 49.3 | 121 / 48.4 |
| | All (log-uniform) | 126 / 42.6 | 126 / 43.2 | 127 / 42.8 | 126 / 42.5 |
| pxfm `f_i1f` | [-π/2, π/2] | 52.5 / 8.0 | 52.5 / 8.0 | 52.5 / 8.0 | 52.5 / 8.1 |
| | All (log-uniform) | 31.1 / 19.8 | 31.1 / 19.8 | 31.1 / 19.8 | 31.6 / 19.8 |
| `mathri_i1f_cr` | [-π/2, π/2] | 52.7 / 7.0<br>(73.7 / 8.1) | 174 / 174<br>(195 / 196) | 177 / 177<br>(196 / 196) | 187 / 187<br>(208 / 209) |
| | All (log-uniform) | 31.5 / 19.2<br>(34.6 / 19.5) | 152 / 151<br>(156 / 156) | 153 / 151<br>(156 / 156) | 165 / 163<br>(165 / 166) |
| `mathri_i1f_cr_x4` | [-π/2, π/2] | 67.4 / 5.9<br>(89.1 / 7.9) | 171 / 43.9<br>(195 / 50.1) | 172 / 43.8<br>(195 / 49.8) | 172 / 44.0<br>(195 / 50.5) |
| | All (log-uniform) | 76.2 / 10.8<br>(87.9 / 12.4) | 171 / 43.8<br>(183 / 47.0) | 171 / 43.9<br>(183 / 47.0) | 172 / 43.2<br>(184 / 46.3) |
| `mathri_i1f_cr_x8` | [-π/2, π/2] | 94.1 / 5.8<br>(117 / 7.3) | 220 / 26.1<br>(235 / 28.0) | 220 / 26.1<br>(236 / 28.1) | 230 / 27.1<br>(246 / 29.2) |
| | All (log-uniform) | 138 / 11.0<br>(162 / 13.1) | 260 / 30.9<br>(278 / 33.4) | 259 / 31.0<br>(278 / 33.3) | 268 / 32.0<br>(289 / 34.5) |
| `mathri_i1f_cr_x16` | [-π/2, π/2] | 115 / 6.3<br>(149 / 7.8) | 267 / 16.3<br>(297 / 18.1) | 270 / 16.5<br>(298 / 18.2) | 281 / 16.9<br>(311 / 18.6) |
| | All (log-uniform) | 204 / 11.0<br>(258 / 13.9) | 343 / 20.9<br>(405 / 24.7) | 345 / 21.1<br>(407 / 25.0) | 357 / 21.6<br>(419 / 25.4) |
| `mathri_i1f_p0` | [-π/2, π/2] | 43.3 / 5.0<br>(58.2 / 6.0) | 55.1 / 9.0<br>(70.3 / 9.1) | 55.1 / 9.0<br>(70.3 / 9.1) | 55.1 / 9.0<br>(70.3 / 9.1) |
| | All (log-uniform) | 42.0 / 17.7<br>(52.2 / 18.8) | 49.5 / 20.8<br>(60.5 / 21.4) | 49.5 / 20.8<br>(60.3 / 21.4) | 49.5 / 20.8<br>(60.4 / 21.4) |
| `mathri_i1f_p0_x4` | [-π/2, π/2] | 49.0 / 3.1<br>(65.0 / 4.3) | 63.2 / 5.7<br>(78.4 / 7.2) | 63.3 / 5.7<br>(78.6 / 7.2) | 63.0 / 5.6<br>(78.5 / 7.2) |
| | All (log-uniform) | 66.2 / 6.8<br>(86.5 / 9.1) | 79.8 / 9.7<br>(100 / 12.4) | 80.0 / 9.7<br>(100 / 12.4) | 79.9 / 9.7<br>(100 / 12.4) |
| `mathri_i1f_p0_x8` | [-π/2, π/2] | 72.5 / 3.0<br>(90.2 / 4.2) | 105 / 6.3<br>(123 / 7.4) | 105 / 6.3<br>(125 / 7.4) | 105 / 6.3<br>(124 / 7.4) |
| | All (log-uniform) | 106 / 6.6<br>(136 / 9.3) | 142 / 10.5<br>(172 / 13.2) | 141 / 10.6<br>(172 / 13.2) | 141 / 10.6<br>(172 / 13.2) |
| `mathri_i1f_p0_x16` | [-π/2, π/2] | 78.6 / 3.6<br>(99.2 / 4.3) | 123 / 5.8<br>(140 / 6.7) | 123 / 5.8<br>(141 / 6.7) | 123 / 5.8<br>(141 / 6.7) |
| | All (log-uniform) | 151 / 7.7<br>(199 / 10.3) | 204 / 10.7<br>(252 / 13.6) | 205 / 10.7<br>(253 / 13.6) | 204 / 10.7<br>(254 / 13.6) |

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

Outside round-to-nearest, `mathri_i0f_p0` and `mathri_i1f_p0` run `…_p0_any`: the series of the `p0` programs in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Mathri/Special/BesselI/F32/P0/Any.lean`](../Mathri/Special/BesselI/F32/P0/Any.lean)).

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
