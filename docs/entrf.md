# `mathri_entrf_*`: binary32 `entr`

`entr(x) = -x·log(x)` for `x > 0`, and `+0` at `±0`. It is `-∞` for `x < 0`, `-∞` included, and at `+∞`; a
NaN gives NaN.

There is no `_cr` and no `_in` yet: a correctly rounded program needs more than binary64 where `-x·log(x)` is
near a rounding boundary, and a search of those cases over every input.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_entrf_p0` | (0, π/2] | 79.0 / 45.5<br>(93.6 / 56.5) | 155 / 155<br>(172 / 173) | 155 / 155<br>(172 / 173) | 155 / 155<br>(172 / 173) |
| | All (log-uniform) | 82.2 / 53.9<br>(96.5 / 66.9) | 157 / 158<br>(174 / 175) | 157 / 158<br>(174 / 175) | 157 / 158<br>(174 / 175) |
| `mathri_entrf_p0_x4` | (0, π/2] | 85.2 / 9.3<br>(96.7 / 12.8) | 167 / 43.4<br>(180 / 46.4) | 168 / 43.1<br>(180 / 46.2) | 166 / 42.8<br>(181 / 46.2) |
| | All (log-uniform) | 85.0 / 9.3<br>(96.7 / 12.8) | 167 / 42.6<br>(181 / 46.1) | 166 / 43.1<br>(181 / 46.1) | 166 / 42.9<br>(180 / 46.2) |
| `mathri_entrf_p0_x8` | (0, π/2] | 116 / 9.2<br>(135 / 11.6) | 211 / 25.6<br>(228 / 27.5) | 211 / 25.5<br>(228 / 27.5) | 211 / 25.6<br>(229 / 27.4) |
| | All (log-uniform) | 116 / 9.2<br>(135 / 11.6) | 211 / 25.6<br>(229 / 27.4) | 212 / 25.6<br>(229 / 27.4) | 211 / 25.6<br>(229 / 27.4) |
| `mathri_entrf_p0_x16` | (0, π/2] | 171 / 9.3<br>(214 / 11.6) | 280 / 17.0<br>(316 / 19.3) | 280 / 16.9<br>(318 / 19.2) | 280 / 16.9<br>(317 / 19.2) |
| | All (log-uniform) | 171 / 9.2<br>(213 / 11.7) | 280 / 16.9<br>(317 / 19.2) | 280 / 16.9<br>(318 / 19.2) | 280 / 17.0<br>(318 / 19.2) |

## `mathri_entrf_p0`

Within one ulp, with no axiom, or `-∞` where that leaves the finite range (`Mathri/Special/Entr/F32/P0/Fn.lean`,
proof `Spec.lean`): `-(x·log(x))` in binary64, rounded once to binary32 as in [`xlogyf`](xlogyf.md), around
the body of `mathri_log_p0`, or without FMA of its FMA-free variant.
