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
| `mathri_i0f_cr` | [-π/2, π/2] | 53.0 / 7.0<br>(75.5 / 8.5) | 174 / 174<br>(196 / 196) | 175 / 176<br>(197 / 199) | 176 / 176<br>(197 / 197) |
| | All (log-uniform) | 24.3 / 19.1<br>(26.1 / 19.4) | 146 / 144<br>(149 / 146) | 146 / 144<br>(149 / 147) | 148 / 146<br>(150 / 148) |
| `mathri_i0f_cr_x4` | [-π/2, π/2] | 62.6 / 4.9<br>(85.8 / 7.1) | 165 / 42.1<br>(191 / 48.7) | 165 / 42.1<br>(191 / 48.8) | 167 / 42.3<br>(192 / 48.5) |
| | All (log-uniform) | 74.7 / 9.6<br>(86.4 / 11.0) | 167 / 42.2<br>(180 / 45.4) | 167 / 42.2<br>(180 / 45.4) | 169 / 42.4<br>(181 / 45.5) |
| `mathri_i0f_cr_x8` | [-π/2, π/2] | 91.4 / 4.8<br>(118 / 6.5) | 206 / 24.5<br>(227 / 27.5) | 207 / 24.6<br>(228 / 27.0) | 217 / 25.6<br>(239 / 28.2) |
| | All (log-uniform) | 135 / 10.2<br>(156 / 12.2) | 242 / 29.1<br>(264 / 32.4) | 244 / 29.2<br>(265 / 32.5) | 254 / 30.2<br>(276 / 32.9) |
| `mathri_i0f_cr_x16` | [-π/2, π/2] | 107 / 4.6<br>(140 / 6.0) | 235 / 14.2<br>(269 / 16.4) | 236 / 14.3<br>(271 / 16.7) | 247 / 14.6<br>(282 / 16.9) |
| | All (log-uniform) | 179 / 9.4<br>(240 / 12.5) | 311 / 18.9<br>(369 / 22.6) | 313 / 19.0<br>(371 / 22.8) | 323 / 19.4<br>(381 / 23.1) |
| `mathri_i0f_p0` | [-π/2, π/2] | 42.8 / 5.0<br>(59.7 / 6.2) | 55.5 / 10.0<br>(72.0 / 10.0) | 55.5 / 10.0<br>(72.0 / 10.0) | 55.5 / 10.0<br>(72.0 / 10.0) |
| | All (log-uniform) | 34.9 / 17.7<br>(42.6 / 18.3) | 40.7 / 20.5<br>(48.7 / 20.8) | 40.8 / 20.5<br>(48.7 / 20.8) | 40.6 / 20.4<br>(48.5 / 20.8) |
| `mathri_i0f_p0_x4` | [-π/2, π/2] | 47.4 / 2.4<br>(65.3 / 3.8) | 61.2 / 4.9<br>(77.7 / 6.6) | 61.2 / 4.9<br>(77.6 / 6.6) | 61.1 / 4.9<br>(77.5 / 6.6) |
| | All (log-uniform) | 63.8 / 5.8<br>(84.8 / 8.1) | 75.5 / 8.2<br>(96.0 / 10.7) | 75.5 / 8.1<br>(96.1 / 10.7) | 75.6 / 8.2<br>(96.1 / 10.7) |
| `mathri_i0f_p0_x8` | [-π/2, π/2] | 69.6 / 2.5<br>(89.5 / 3.6) | 103 / 4.9<br>(122 / 6.1) | 103 / 4.9<br>(122 / 6.1) | 103 / 4.9<br>(122 / 6.1) |
| | All (log-uniform) | 102 / 5.7<br>(131 / 8.1) | 135 / 8.4<br>(163 / 11.1) | 135 / 8.4<br>(163 / 11.1) | 135 / 8.4<br>(163 / 11.1) |
| `mathri_i0f_p0_x16` | [-π/2, π/2] | 75.2 / 2.3<br>(102 / 3.4) | 121 / 4.5<br>(146 / 5.8) | 122 / 4.6<br>(146 / 5.8) | 121 / 4.5<br>(146 / 5.8) |
| | All (log-uniform) | 143 / 6.1<br>(194 / 9.0) | 182 / 8.6<br>(238 / 11.8) | 182 / 8.6<br>(237 / 11.8) | 182 / 8.6<br>(237 / 11.8) |
| GSL `gsl_sf_bessel_I1` | [-π/2, π/2] | 109 / 34.8 | 109 / 34.7 | 109 / 34.8 | 109 / 34.7 |
| | All (log-uniform) | 45.3 / 33.4 | 44.8 / 32.3 | 45.0 / 32.4 | 45.2 / 32.6 |
| Cephes `i1f` | [-π/2, π/2] | 120 / 49.2 | 121 / 48.4 | 121 / 49.3 | 121 / 48.4 |
| | All (log-uniform) | 126 / 42.6 | 126 / 43.2 | 127 / 42.8 | 126 / 42.5 |
| pxfm `f_i1f` | [-π/2, π/2] | 52.5 / 8.0 | 52.5 / 8.0 | 52.5 / 8.0 | 52.5 / 8.1 |
| | All (log-uniform) | 31.1 / 19.8 | 31.1 / 19.8 | 31.1 / 19.8 | 31.6 / 19.8 |
| `mathri_i1f_cr` | [-π/2, π/2] | 52.6 / 7.0<br>(73.6 / 8.2) | 174 / 174<br>(195 / 196) | 175 / 176<br>(196 / 197) | 189 / 188<br>(208 / 208) |
| | All (log-uniform) | 31.5 / 19.2<br>(34.5 / 19.5) | 153 / 153<br>(152 / 154) | 154 / 153<br>(152 / 153) | 165 / 164<br>(164 / 165) |
| `mathri_i1f_cr_x4` | [-π/2, π/2] | 65.6 / 5.6<br>(87.6 / 7.8) | 172 / 44.2<br>(193 / 50.2) | 172 / 44.2<br>(193 / 50.2) | 173 / 44.0<br>(194 / 49.6) |
| | All (log-uniform) | 75.3 / 10.5<br>(86.9 / 12.1) | 171 / 43.1<br>(183 / 46.1) | 171 / 43.1<br>(183 / 46.0) | 172 / 43.2<br>(184 / 46.3) |
| `mathri_i1f_cr_x8` | [-π/2, π/2] | 92.9 / 5.2<br>(119 / 7.0) | 207 / 24.8<br>(233 / 27.9) | 208 / 24.8<br>(235 / 27.9) | 218 / 26.0<br>(245 / 29.0) |
| | All (log-uniform) | 136 / 10.7<br>(156 / 12.6) | 252 / 30.0<br>(275 / 33.2) | 253 / 30.4<br>(278 / 33.6) | 262 / 31.5<br>(287 / 34.3) |
| `mathri_i1f_cr_x16` | [-π/2, π/2] | 114 / 5.2<br>(142 / 6.6) | 249 / 15.1<br>(301 / 18.1) | 250 / 15.1<br>(301 / 18.3) | 263 / 15.7<br>(312 / 18.7) |
| | All (log-uniform) | 190 / 9.7<br>(244 / 12.8) | 336 / 20.6<br>(396 / 24.1) | 338 / 20.7<br>(396 / 24.3) | 350 / 21.3<br>(407 / 24.6) |
| `mathri_i1f_p0` | [-π/2, π/2] | 43.0 / 5.0<br>(58.2 / 6.0) | 55.8 / 10.0<br>(70.5 / 10.0) | 55.8 / 10.0<br>(70.5 / 10.0) | 55.8 / 10.0<br>(70.5 / 10.0) |
| | All (log-uniform) | 42.5 / 17.5<br>(52.7 / 18.3) | 49.3 / 20.8<br>(60.0 / 21.3) | 49.3 / 20.8<br>(60.0 / 21.3) | 49.3 / 20.8<br>(60.0 / 21.3) |
| `mathri_i1f_p0_x4` | [-π/2, π/2] | 50.4 / 2.8<br>(64.9 / 4.0) | 62.4 / 5.3<br>(78.0 / 6.9) | 62.3 / 5.3<br>(78.0 / 6.9) | 62.3 / 5.3<br>(77.9 / 6.9) |
| | All (log-uniform) | 66.8 / 6.5<br>(86.4 / 8.8) | 79.2 / 9.3<br>(99.2 / 11.9) | 79.3 / 9.3<br>(99.0 / 11.9) | 79.3 / 9.3<br>(99.0 / 11.9) |
| `mathri_i1f_p0_x8` | [-π/2, π/2] | 73.5 / 2.7<br>(91.7 / 3.8) | 106 / 5.4<br>(123 / 6.5) | 106 / 5.4<br>(123 / 6.5) | 106 / 5.4<br>(123 / 6.5) |
| | All (log-uniform) | 109 / 6.3<br>(133 / 8.4) | 142 / 9.6<br>(168 / 12.3) | 142 / 9.7<br>(168 / 12.3) | 142 / 9.7<br>(168 / 12.3) |
| `mathri_i1f_p0_x16` | [-π/2, π/2] | 81.5 / 2.6<br>(102 / 3.6) | 126 / 5.0<br>(146 / 6.1) | 126 / 5.1<br>(146 / 6.1) | 126 / 5.1<br>(146 / 6.1) |
| | All (log-uniform) | 146 / 6.6<br>(199 / 9.4) | 199 / 9.8<br>(250 / 12.8) | 199 / 9.8<br>(250 / 12.8) | 199 / 9.8<br>(250 / 12.9) |

## Accuracy

- `_p0`, with no axiom: within an ulp of the exact value.
- `_cr` and `_in`, under `Mathri.TMD.i0f_cell` and `Mathri.TMD.i1f_cell`. The directed modes of `_cr` come from
  `_in`.

There is no binary64 version: its range, up to `|x| ≈ 713`, would take hundreds of terms, with coefficients
below the smallest normal number and an error of many ulps.

## Programs

With `h = x/2` and `t = h²`, both exact in binary64, the series

    I₀(x) = Σ t^k/k!²            I₁(x) = h·Σ t^k/(k!·(k+1)!)

then one rounding to binary32. `_cr` evaluates it by Horner's scheme in `t`. `_p0` and `_in` take four
coefficients at a time, a step of Horner's scheme in `t⁴`:

    r ← r·t⁴ + ((c₃·t + c₂)·t² + (c₁·t + c₀))

which is a shorter chain of dependent operations. Where the coefficients above the point at which a row enters
the chain (below) are not a multiple of four, the top ones are taken by Horner's scheme in `t`. `_cr` keeps
Horner's scheme, as four at a time costs it throughput.

The SPMD versions of `_p0`, and with hardware FMA those of `_in`, run Horner's scheme in `t` as well
(`…P0.Inst.i0f_p0Spmd`, `…IN.Inst.i0f_inSpmd`). Four at a time keeps `t`, `t²`, `t⁴` and the parts of a group
live at once, which for the 8 and 16 lanes of NEON (4 and 8 registers a value) is more than the registers hold:
the throughput of `_p0` would be up to 58% worse on 16 lanes. Without FMA the lanes of `_in` run the scalar
program, which is faster there.

The number of terms depends on `|x|`:

| `\|x\| <`    | 2  | 8  | 16 | 32 | 64 | overflow |
|--------------|----|----|----|----|----|----------|
| `i0f`, `_p0` | 9  | 16 | 24 | 38 | 62 | 81       |
| `i1f`, `_p0` | 8  | 16 | 24 | 37 | 61 | 80       |
| `i0f`, `_cr` | 12 | 21 | 30 | 45 | 71 | 92       |
| `i1f`, `_cr` | 11 | 20 | 30 | 45 | 71 | 91       |

One chain serves every row (`Mathri.Special.BesselI.segIR`): a row enters it at the coefficient where its own polynomial
starts, and the tests are nested in it, the longest polynomial innermost. The value is that of a chain per row
(`segIR_eval`). The groups of four of `_p0` and `_in` start at the coefficient where the row enters. A chain per row evaluates several of them where the lanes of a vector disagree, and takes a stack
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

- **Rounding** (`Mathri.Special.BesselI.horn_err`, `segGoQ_err`). All the coefficients and `t` are positive, so
  nothing cancels: a step of Horner's scheme takes a relative error `ε` to at most `ε + 17/8·2^-53`, with an FMA
  or with a product and a sum. A step in `t⁴`, with `t²` and `t⁴` rounded, adds less than the four steps in `t`
  that it replaces, so both schemes have the bound `(n + 1)·17/8·2^-53` for `n + 1` terms. No interval
  certificate is needed.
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
