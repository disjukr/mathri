# `mathri_chif_*` and `mathri_chi_*`: `chi`

`chi x = Chi(x) = γ + ln x + ∫₀ˣ (cosh(t) - 1)/t dt`, the hyperbolic cosine integral, for `x > 0`. It increases from `-∞`,
vanishes at `0.52382257…` and is about `e^x/(2x)` for large `x`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_Chi` | (0, π/2] | 299 / 178 | 298 / 178 | 297 / 178 | 297 / 178 |
| | All (log-uniform) | 167 / 110 | 168 / 109 | 169 / 109 | 168 / 109 |
| Cephes `shichif` | (0, π/2] | 191 / 116 | 192 / 114 | 191 / 114 | 192 / 114 |
| | All (log-uniform) | 80.0 / 40.6 | 80.5 / 40.0 | 80.0 / 40.0 | 80.4 / 39.9 |
| `mathri_chif_p0` | (0, π/2] | 58.8 / 16.2<br>(73.7 / 20.8) | 138 / 140<br>(153 / 156) | 138 / 140<br>(153 / 156) | 138 / 140<br>(153 / 156) |
| | All (log-uniform) | 51.0 / 27.5<br>(61.6 / 32.7) | 138 / 142<br>(149 / 154) | 138 / 142<br>(149 / 154) | 139 / 142<br>(149 / 154) |
| `mathri_chif_p0_x4` | (0, π/2] | 121 / 21.6<br>(141 / 26.9) | 204 / 52.5<br>(226 / 58.0) | 204 / 52.5<br>(226 / 58.0) | 204 / 52.4<br>(226 / 58.0) |
| | All (log-uniform) | 146 / 32.9<br>(169 / 38.7) | 234 / 59.0<br>(258 / 64.9) | 233 / 58.9<br>(258 / 64.9) | 234 / 59.0<br>(258 / 65.0) |
| `mathri_chif_p0_x8` | (0, π/2] | 216 / 22.6<br>(268 / 29.0) | 309 / 37.3<br>(362 / 44.0) | 309 / 37.4<br>(362 / 44.0) | 308 / 37.4<br>(362 / 44.0) |
| | All (log-uniform) | 314 / 36.5<br>(385 / 45.8) | 411 / 50.0<br>(480 / 58.5) | 412 / 50.0<br>(480 / 58.6) | 411 / 50.0<br>(480 / 58.5) |
| `mathri_chif_p0_x16` | (0, π/2] | 423 / 24.2<br>(666 / 39.8) | 526 / 32.1<br>(779 / 47.9) | 526 / 32.1<br>(781 / 48.0) | 526 / 32.2<br>(778 / 47.9) |
| | All (log-uniform) | 749 / 45.8<br>(952 / 58.6) | 856 / 52.9<br>(1060 / 65.8) | 855 / 53.0<br>(1063 / 66.0) | 857 / 53.1<br>(1061 / 66.1) |
| GSL `gsl_sf_Chi` | (0, π/2] | 293 / 174 | 292 / 174 | 292 / 174 | 292 / 174 |
| | All (log-uniform) | 147 / 98.2 | 147 / 97.8 | 147 / 98.0 | 146 / 98.0 |
| Cephes `shichi` | (0, π/2] | 254 / 195 | 254 / 195 | 254 / 196 | 254 / 195 |
| | All (log-uniform) | 62.8 / 42.7 | 62.8 / 41.6 | 62.4 / 41.7 | 62.4 / 41.7 |
| `mathri_chi_p0` | (0, π/2] | 52.7 / 14.2<br>(67.2 / 19.4) | 134 / 134<br>(149 / 151) | 134 / 134<br>(149 / 152) | 134 / 134<br>(149 / 151) |
| | All (log-uniform) | 43.1 / 23.7<br>(53.6 / 28.6) | 134 / 134<br>(147 / 146) | 134 / 134<br>(147 / 146) | 134 / 133<br>(147 / 146) |
| `mathri_chi_p0_x2` | (0, π/2] | 79.5 / 18.7<br>(90.1 / 23.3) | 165 / 84.6<br>(174 / 89.3) | 165 / 84.2<br>(175 / 89.4) | 165 / 84.7<br>(175 / 89.5) |
| | All (log-uniform) | 86.5 / 24.4<br>(93.6 / 29.5) | 171 / 87.0<br>(180 / 91.7) | 171 / 86.9<br>(180 / 91.6) | 171 / 86.9<br>(180 / 91.7) |
| `mathri_chi_p0_x4` | (0, π/2] | 136 / 22.4<br>(154 / 27.2) | 228 / 54.2<br>(247 / 59.7) | 228 / 54.2<br>(247 / 59.6) | 227 / 54.2<br>(247 / 59.7) |
| | All (log-uniform) | 141 / 30.0<br>(164 / 35.9) | 242 / 57.4<br>(265 / 63.9) | 242 / 57.2<br>(265 / 63.8) | 242 / 57.4<br>(264 / 63.6) |
| `mathri_chi_p0_x8` | (0, π/2] | 208 / 22.2<br>(262 / 28.9) | 310 / 37.7<br>(366 / 44.6) | 310 / 37.7<br>(367 / 44.5) | 310 / 37.5<br>(366 / 44.5) |
| | All (log-uniform) | 264 / 31.2<br>(326 / 39.1) | 371 / 45.3<br>(437 / 53.6) | 370 / 45.3<br>(437 / 53.6) | 371 / 45.2<br>(438 / 53.6) |

## What they promise

`mathri_chif_p0` and `mathri_chi_p0` are within an ulp for every finite `x > 0` whose `Chi(x)` is below `2^128`
(`x < 93.94…`) or `2^1024` (`x < 717.04…`), next to the zero and for subnormal `x` included, and give `+∞` beyond
(`Mathri.Special.Chi.F32.P0.Gen.p0`, `Mathri.Special.Chi.F64.P0.Gen.p0`). `±0` give `-∞`, `+∞` gives `+∞`, NaN gives NaN.

`x < 0` gives NaN: `Chi` has a branch cut there, `Chi(-x) = Chi(x) ± iπ`. Libraries differ: Cephes, and SciPy with it, give
the real part `Chi(|x|)`.

Every name `_p0`, `_p1`, … runs the one program of its format. The proofs are for round-to-nearest, and use no axiom but
Lean's three. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The binary64 program

`Mathri/Special/Chi/F64/Fn.lean`:

    2^-1022 ≤ x < 1/4    γ + log x + x²·(1/4 + x²/96 + …)       the logarithm as a pair of doubles
    1/4 ≤ x < 22         the row of x: Chi(c + z), z = x - c exact; 16 centers c to a binade below 8, then c = k/4
    22 ≤ x < 718         Ei(x)/2 = h(1/x)/(2x)·e^x
    otherwise            out of line: subnormal x, 0, overflow, x < 0, infinities, NaN

From `1/4` on it is the program of `mathri_shi_p0` ([shi.md](shi.md)) with tables of its own
([`tools/gen_shichi64.py`](../tools/gen_shichi64.py)). As for `expint` ([expint.md](expint.md)), the row of the zero has the
double next to the zero as its center, so that the result keeps its relative accuracy.

## The binary32 program

`mathri_chif_p0` calls the binary64 program and rounds its result once (`Mathri/Special/Chi/F32/P0/Spec.lean`): a value
within an ulp of binary64 rounds to one of the two neighbours in binary32.

## The proof

As for `shi`, with `ln x` added to the series. The zero of `Chi` is nearly half an ulp away from the double next to it, so
that more numbers around it are checked one by one (`Mathri.Special.F64.LogRow.zero_ulp_wide`). `Chi(x) = (Ei(x) - E₁(x))/2`
for large `x`.

## Tests

`tests/ext_chi.c` compares both functions and their SPMD versions with the series in MPFR on random inputs, next to the zero
and at the ends of the program's ranges (`tools/check_ext.py`).
