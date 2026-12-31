# `mathri_entr_*`: binary64 `entr`

`entr(x) = -x·log(x)`, with the special inputs of [`entrf`](entrf.md). There is no `_cr` and no `_in`, for
want of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_entr_p0` | (0, π/2] | 211 / 87.3<br>(212 / 88.0) | 295 / 296<br>(296 / 299) | 295 / 296<br>(296 / 296) | 294 / 296<br>(298 / 300) |
| | All (log-uniform) | 214 / 92.5<br>(217 / 93.0) | 299 / 300<br>(300 / 301) | 299 / 300<br>(300 / 301) | 298 / 300<br>(300 / 301) |
| `mathri_entr_p0_x2` | (0, π/2] | 207 / 57.6<br>(207 / 57.7) | 292 / 148<br>(290 / 146) | 292 / 148<br>(290 / 146) | 292 / 148<br>(291 / 146) |
| | All (log-uniform) | 209 / 66.7<br>(209 / 66.6) | 296 / 150<br>(296 / 150) | 296 / 150<br>(296 / 150) | 296 / 150<br>(296 / 150) |
| `mathri_entr_p0_x4` | (0, π/2] | 246 / 48.3<br>(247 / 48.3) | 342 / 83.5<br>(342 / 83.5) | 342 / 83.5<br>(342 / 83.5) | 342 / 83.6<br>(343 / 83.5) |
| | All (log-uniform) | 265 / 55.8<br>(265 / 55.9) | 361 / 87.2<br>(361 / 87.2) | 360 / 87.2<br>(360 / 87.2) | 360 / 87.2<br>(360 / 87.2) |
| `mathri_entr_p0_x8` | (0, π/2] | 353 / 40.4<br>(351 / 40.3) | 456 / 56.1<br>(456 / 55.7) | 456 / 56.0<br>(457 / 55.8) | 456 / 56.1<br>(457 / 55.7) |
| | All (log-uniform) | 402 / 46.1<br>(401 / 46.1) | 505 / 62.1<br>(506 / 62.0) | 505 / 62.1<br>(506 / 62.0) | 505 / 62.1<br>(506 / 62.1) |
| `mathri_entr_p2` | (0, π/2] | 66.6 / 12.5<br>(84.6 / 19.1) | 149 / 149<br>(163 / 165) | 149 / 149<br>(163 / 165) | 148 / 149<br>(163 / 165) |
| | All (log-uniform) | 66.6 / 12.5<br>(84.7 / 19.1) | 148 / 149<br>(163 / 165) | 148 / 149<br>(163 / 165) | 148 / 149<br>(163 / 165) |
| `mathri_entr_p2_x2` | (0, π/2] | 81.7 / 12.4<br>(91.8 / 15.9) | 170 / 84.8<br>(183 / 92.6) | 170 / 84.9<br>(183 / 92.5) | 169 / 84.5<br>(183 / 92.4) |
| | All (log-uniform) | 81.7 / 12.3<br>(91.8 / 15.9) | 170 / 84.6<br>(183 / 92.6) | 169 / 84.6<br>(183 / 92.4) | 169 / 84.5<br>(183 / 92.4) |
| `mathri_entr_p2_x4` | (0, π/2] | 106 / 11.8<br>(119 / 14.9) | 201 / 47.8<br>(214 / 51.5) | 200 / 48.0<br>(213 / 51.5) | 200 / 47.9<br>(214 / 51.6) |
| | All (log-uniform) | 106 / 11.7<br>(119 / 14.9) | 200 / 47.8<br>(214 / 51.6) | 201 / 47.8<br>(214 / 51.6) | 201 / 47.9<br>(214 / 51.6) |
| `mathri_entr_p2_x8` | (0, π/2] | 123 / 10.5<br>(141 / 13.3) | 220 / 26.6<br>(239 / 29.1) | 218 / 26.6<br>(238 / 29.2) | 219 / 26.8<br>(239 / 29.0) |
| | All (log-uniform) | 123 / 10.6<br>(141 / 13.4) | 219 / 26.7<br>(239 / 29.2) | 219 / 26.8<br>(238 / 29.1) | 219 / 26.7<br>(239 / 29.2) |

## `mathri_entr_p0`

Within one ulp, with no axiom, or `-∞` where the largest finite value is within one ulp or passed
(`Mathri/Special/Entr/F64/P0/Gen.lean`): the kernel of [`mathri_xlogy_p0`](xlogy.md) at `(-x, x)`. It is
built with FMA or without, as that is.

## `mathri_entr_p2`

Within 4 ulp, with no axiom, or `-∞` where that leaves the finite range (`Mathri/Special/Entr/F64/P2/Fn.lean`, proof
`Spec.lean`, the special inputs `Mathri/Special/Entr/F64/Shell.lean`): the logarithm and the signed product of [`mathri_xlogy_p2`](xlogy.md), at `(-x, x)`.

Outside round-to-nearest a program of the caller's mode runs on `|x| < 2^1000`, within 4 ulp too
(`Mathri/Special/Entr/F64/AnyMode.lean`): the same steps, with a `log` of that mode within one ulp.
