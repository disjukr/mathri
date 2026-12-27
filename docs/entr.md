# `mathri_entr_*`: binary64 `entr`

`entr(x) = -x·log(x)`, with the special inputs of [`entrf`](entrf.md). There is no `_cr` and no `_in`, for
want of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_entr_p0` | (0, π/2] | 209 / 87.5<br>(209 / 87.5) | 293 / 295<br>(291 / 293) | 292 / 295<br>(292 / 294) | 292 / 293<br>(290 / 293) |
| | All (log-uniform) | 214 / 92.5<br>(214 / 92.5) | 297 / 299<br>(298 / 299) | 297 / 299<br>(298 / 299) | 294 / 295<br>(297 / 299) |
| `mathri_entr_p0_x2` | (0, π/2] | 207 / 57.9<br>(207 / 58.2) | 291 / 146<br>(291 / 146) | 290 / 146<br>(291 / 146) | 290 / 146<br>(290 / 146) |
| | All (log-uniform) | 210 / 66.8<br>(210 / 66.7) | 295 / 150<br>(295 / 150) | 295 / 150<br>(295 / 150) | 294 / 150<br>(295 / 150) |
| `mathri_entr_p0_x4` | (0, π/2] | 247 / 49.0<br>(248 / 48.8) | 341 / 82.8<br>(342 / 82.8) | 342 / 82.8<br>(341 / 82.7) | 341 / 82.7<br>(342 / 82.8) |
| | All (log-uniform) | 266 / 56.5<br>(267 / 56.5) | 360 / 87.8<br>(361 / 87.8) | 362 / 87.8<br>(361 / 87.7) | 361 / 87.7<br>(361 / 87.8) |
| `mathri_entr_p0_x8` | (0, π/2] | 355 / 40.7<br>(355 / 40.5) | 457 / 56.3<br>(458 / 56.4) | 458 / 56.4<br>(458 / 56.5) | 458 / 56.5<br>(458 / 56.4) |
| | All (log-uniform) | 401 / 46.5<br>(401 / 46.4) | 505 / 62.2<br>(506 / 62.4) | 506 / 62.4<br>(506 / 62.4) | 506 / 62.4<br>(505 / 62.4) |
| `mathri_entr_p2` | (0, π/2] | 67.6 / 12.4<br>(84.3 / 18.9) | 148 / 148<br>(164 / 166) | 148 / 148<br>(164 / 166) | 147 / 148<br>(164 / 166) |
| | All (log-uniform) | 67.0 / 12.4<br>(85.4 / 18.9) | 148 / 148<br>(164 / 166) | 148 / 148<br>(164 / 166) | 147 / 148<br>(164 / 166) |
| `mathri_entr_p2_x2` | (0, π/2] | 82.3 / 12.6<br>(91.9 / 15.9) | 169 / 85.8<br>(181 / 91.3) | 169 / 85.8<br>(181 / 91.3) | 169 / 85.6<br>(181 / 91.4) |
| | All (log-uniform) | 82.4 / 12.5<br>(91.9 / 15.9) | 169 / 85.7<br>(181 / 91.6) | 169 / 85.7<br>(181 / 91.4) | 169 / 85.6<br>(181 / 91.3) |
| `mathri_entr_p2_x4` | (0, π/2] | 106 / 12.7<br>(118 / 15.1) | 198 / 47.3<br>(209 / 50.5) | 199 / 47.5<br>(211 / 50.7) | 197 / 47.2<br>(210 / 50.7) |
| | All (log-uniform) | 105 / 12.5<br>(119 / 15.1) | 198 / 47.4<br>(210 / 50.5) | 199 / 47.4<br>(210 / 50.8) | 198 / 47.3<br>(209 / 50.4) |
| `mathri_entr_p2_x8` | (0, π/2] | 121 / 11.5<br>(140 / 13.8) | 227 / 27.2<br>(242 / 29.3) | 228 / 27.3<br>(242 / 29.3) | 228 / 27.3<br>(242 / 29.3) |
| | All (log-uniform) | 121 / 11.4<br>(140 / 13.7) | 227 / 27.2<br>(242 / 29.2) | 228 / 27.3<br>(242 / 29.3) | 228 / 27.4<br>(242 / 29.2) |

## `mathri_entr_p0`

Within one ulp, with no axiom, or `-∞` where the largest finite value is within one ulp or passed
(`Mathri/Special/Entr/F64/P0/Gen.lean`): the kernel of [`mathri_xlogy_p0`](xlogy.md) at `(-x, x)`. There is no FMA in
it, so both builds run the same program.

## `mathri_entr_p2`

Within 4 ulp, with no axiom, or `-∞` where that leaves the finite range (`Mathri/Special/Entr/F64/P2/Fn.lean`, proof
`Spec.lean`, the special inputs `Mathri/Special/Entr/F64/Shell.lean`): the logarithm and the signed product of [`mathri_xlogy_p2`](xlogy.md), at `(-x, x)`.
