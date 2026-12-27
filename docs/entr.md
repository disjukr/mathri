# `mathri_entr_*`: binary64 `entr`

`entr(x) = -x·log(x)`, with the special inputs of [`entrf`](entrf.md). There is no `_cr` and no `_in`, for
want of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_entr_p0` | (0, π/2] | 210 / 87.3<br>(210 / 87.6) | 292 / 294<br>(291 / 293) | 292 / 294<br>(291 / 293) | 291 / 292<br>(292 / 294) |
| | All (log-uniform) | 214 / 92.5<br>(214 / 92.6) | 297 / 299<br>(298 / 299) | 298 / 299<br>(297 / 299) | 298 / 299<br>(297 / 299) |
| `mathri_entr_p0_x2` | (0, π/2] | 207 / 58.1<br>(207 / 57.9) | 291 / 146<br>(294 / 146) | 290 / 147<br>(290 / 146) | 290 / 146<br>(290 / 146) |
| | All (log-uniform) | 210 / 66.7<br>(210 / 66.8) | 295 / 150<br>(295 / 150) | 295 / 150<br>(295 / 150) | 295 / 150<br>(295 / 150) |
| `mathri_entr_p0_x4` | (0, π/2] | 247 / 48.6<br>(247 / 48.7) | 342 / 82.9<br>(342 / 82.7) | 342 / 83.1<br>(341 / 82.8) | 342 / 83.0<br>(341 / 82.7) |
| | All (log-uniform) | 267 / 56.5<br>(266 / 56.4) | 361 / 87.9<br>(361 / 87.8) | 361 / 87.9<br>(360 / 87.8) | 362 / 87.9<br>(362 / 87.8) |
| `mathri_entr_p0_x8` | (0, π/2] | 355 / 40.6<br>(354 / 40.6) | 457 / 56.3<br>(458 / 56.3) | 456 / 56.4<br>(457 / 56.4) | 457 / 56.2<br>(458 / 56.3) |
| | All (log-uniform) | 401 / 46.4<br>(401 / 46.4) | 505 / 62.2<br>(505 / 62.1) | 505 / 62.2<br>(505 / 62.2) | 505 / 62.1<br>(505 / 62.2) |
| `mathri_entr_p2` | (0, π/2] | 67.2 / 12.3<br>(84.4 / 18.9) | 148 / 148<br>(164 / 166) | 148 / 148<br>(164 / 166) | 148 / 148<br>(164 / 166) |
| | All (log-uniform) | 67.0 / 12.4<br>(85.4 / 18.9) | 148 / 148<br>(164 / 166) | 148 / 148<br>(164 / 166) | 147 / 148<br>(164 / 165) |
| `mathri_entr_p2_x2` | (0, π/2] | 82.3 / 12.5<br>(91.9 / 15.9) | 169 / 85.7<br>(181 / 91.5) | 169 / 85.6<br>(181 / 91.2) | 169 / 85.7<br>(181 / 91.3) |
| | All (log-uniform) | 82.3 / 12.6<br>(91.8 / 15.9) | 169 / 85.7<br>(181 / 91.2) | 169 / 85.6<br>(181 / 91.3) | 169 / 85.6<br>(181 / 91.3) |
| `mathri_entr_p2_x4` | (0, π/2] | 105 / 12.4<br>(119 / 15.0) | 199 / 47.2<br>(209 / 50.2) | 199 / 47.2<br>(211 / 50.6) | 200 / 47.3<br>(210 / 50.4) |
| | All (log-uniform) | 105 / 12.4<br>(119 / 15.1) | 199 / 47.2<br>(209 / 50.2) | 199 / 47.3<br>(209 / 50.3) | 198 / 47.2<br>(210 / 50.5) |
| `mathri_entr_p2_x8` | (0, π/2] | 121 / 11.4<br>(140 / 13.8) | 228 / 27.3<br>(242 / 29.2) | 227 / 27.3<br>(242 / 29.2) | 228 / 27.3<br>(242 / 29.2) |
| | All (log-uniform) | 121 / 11.4<br>(140 / 13.8) | 228 / 27.2<br>(242 / 29.2) | 228 / 27.3<br>(241 / 29.2) | 228 / 27.3<br>(243 / 29.1) |

## `mathri_entr_p0`

Within one ulp, with no axiom, or `-∞` where the largest finite value is within one ulp or passed
(`Mathri/Special/Entr/F64/P0/Gen.lean`): the kernel of [`mathri_xlogy_p0`](xlogy.md) at `(-x, x)`. There is no FMA in
it, so both builds run the same program.

## `mathri_entr_p2`

Within 4 ulp, with no axiom, or `-∞` where that leaves the finite range (`Mathri/Special/Entr/F64/P2/Fn.lean`, proof
`Spec.lean`, the special inputs `Mathri/Special/Entr/F64/Shell.lean`): the logarithm and the signed product of [`mathri_xlogy_p2`](xlogy.md), at `(-x, x)`.
