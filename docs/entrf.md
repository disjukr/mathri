# `mathri_entrf_*`: binary32 `entr`

`entr(x) = -x·log(x)` for `x > 0`, and `+0` at `±0`. It is `-∞` for `x < 0`, `-∞` included, and at `+∞`; a
NaN gives NaN.

There is no `_cr` and no `_in` yet: a correctly rounded program needs more than binary64 where `-x·log(x)` is
near a rounding boundary, and a search of those cases over every input.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_entrf_p0` | (0, π/2] | 79.4 / 46.1<br>(94.6 / 57.1) | 156 / 158<br>(175 / 175) | 156 / 158<br>(175 / 175) | 155 / 157<br>(175 / 175) |
| | All (log-uniform) | 82.2 / 53.3<br>(96.7 / 65.7) | 158 / 159<br>(177 / 177) | 158 / 159<br>(177 / 177) | 158 / 159<br>(177 / 177) |
| `mathri_entrf_p0_x4` | (0, π/2] | 84.2 / 9.2<br>(95.7 / 12.5) | 165 / 42.4<br>(177 / 45.9) | 165 / 42.5<br>(177 / 45.9) | 165 / 42.9<br>(177 / 45.7) |
| | All (log-uniform) | 84.3 / 9.2<br>(95.8 / 12.4) | 165 / 42.5<br>(177 / 45.6) | 165 / 42.5<br>(177 / 45.6) | 165 / 42.5<br>(177 / 46.1) |
| `mathri_entrf_p0_x8` | (0, π/2] | 119 / 8.6<br>(135 / 11.3) | 209 / 25.4<br>(229 / 27.9) | 209 / 25.5<br>(229 / 27.8) | 209 / 25.4<br>(229 / 27.9) |
| | All (log-uniform) | 119 / 8.6<br>(135 / 11.2) | 209 / 25.4<br>(228 / 27.8) | 209 / 25.4<br>(229 / 27.8) | 209 / 25.4<br>(228 / 28.0) |
| `mathri_entrf_p0_x16` | (0, π/2] | 173 / 9.4<br>(217 / 11.7) | 274 / 16.9<br>(316 / 19.2) | 275 / 16.9<br>(316 / 19.2) | 275 / 16.8<br>(317 / 19.2) |
| | All (log-uniform) | 173 / 9.3<br>(218 / 11.9) | 275 / 16.8<br>(317 / 19.2) | 274 / 16.8<br>(316 / 19.2) | 274 / 16.8<br>(316 / 19.2) |

## `mathri_entrf_p0`

Within one ulp, with no axiom, or `-∞` where that leaves the finite range (`Mathri/Special/Entr/F32/P0/Fn.lean`,
proof `Spec.lean`): `-(x·log(x))` in binary64, rounded once to binary32 as in [`xlogyf`](xlogyf.md), around
the body of `mathri_log_p0`, or without FMA of its FMA-free variant.

That is the program of the SPMD versions in round-to-nearest. The scalar function, in every mode, and the SPMD
versions outside round-to-nearest run a program of the caller's mode, within an ulp too, with no change of the mode
(`Mathri/Special/Entr/F32/P0/Any.lean`): `-(x·log(x))` in binary64 in that mode, rounded to nearest on its words
as that of [`xlogyf`](xlogyf.md).
Its logarithm is less accurate, and in scalar code that is up to three times faster; over lanes the first program is
the faster one.
