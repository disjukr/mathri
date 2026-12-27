# `mathri_acotf_*` and `mathri_acot_*`

`acot(x) = atan(1/x)`, the odd branch with values in `[-π/2, π/2]`: `±0` give `±RN(π/2)`, `±∞` give `±0`,
NaN gives NaN.

| Program | Accuracy | Theorem | Axiom |
|---|---|---|---|
| `mathri_acotf_cr` | correctly rounded, in every rounding mode | `Mathri.Special.Acot.F32.CR.Gen.cr` | `Mathri.TMD.atan2f_tmd` |
| `mathri_acotf_in` | strict enclosure | `Mathri.Special.Acot.F32.IN.Gen.certified` | `Mathri.TMD.atan2f_in_tmd` |
| `mathri_acot_p0` | within 1 ulp | `Mathri.Special.Acot.F64.P0.Gen.certified` | none |

No FMA: one program serves both ladders. Every `mathri_acotf_pN` runs `mathri_acotf_cr`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_acot_p0` | [-π/2, π/2] | 122 / 26.4<br>(122 / 26.0) | 206 / 206<br>(206 / 206) | 206 / 206<br>(205 / 206) | 206 / 206<br>(206 / 206) |
| | All (log-uniform) | 34.5 / 23.6<br>(35.1 / 23.2) | 121 / 124<br>(120 / 123) | 121 / 124<br>(121 / 124) | 121 / 124<br>(121 / 124) |
| `mathri_acot_p0_x2` | [-π/2, π/2] | 127 / 24.2<br>(127 / 24.4) | 209 / 105<br>(208 / 105) | 209 / 105<br>(209 / 105) | 208 / 106<br>(209 / 105) |
| | All (log-uniform) | 69.2 / 21.2<br>(69.2 / 21.3) | 149 / 76.9<br>(149 / 76.9) | 148 / 76.8<br>(149 / 76.8) | 148 / 76.7<br>(148 / 76.6) |
| `mathri_acot_p0_x4` | [-π/2, π/2] | 174 / 23.9<br>(174 / 23.8) | 264 / 64.8<br>(264 / 64.7) | 264 / 64.8<br>(264 / 64.6) | 263 / 64.7<br>(264 / 64.5) |
| | All (log-uniform) | 113 / 16.9<br>(113 / 16.9) | 201 / 47.5<br>(202 / 47.4) | 201 / 47.1<br>(201 / 47.5) | 200 / 47.2<br>(201 / 47.4) |
| `mathri_acot_p0_x8` | [-π/2, π/2] | 224 / 23.4<br>(224 / 23.3) | 340 / 41.7<br>(344 / 41.9) | 339 / 41.5<br>(343 / 41.8) | 341 / 41.5<br>(342 / 41.7) |
| | All (log-uniform) | 172 / 18.8<br>(172 / 18.8) | 273 / 32.7<br>(274 / 32.7) | 272 / 32.5<br>(273 / 32.6) | 273 / 32.6<br>(273 / 32.7) |
| `mathri_acotf_cr` | [-π/2, π/2] | 103 / 19.6<br>(103 / 19.5) | 219 / 216<br>(221 / 216) | 218 / 217<br>(218 / 217) | 228 / 226<br>(225 / 225) |
| | All (log-uniform) | 96.9 / 34.9<br>(96.2 / 34.8) | 215 / 210<br>(215 / 210) | 211 / 211<br>(211 / 211) | 221 / 220<br>(221 / 220) |
| `mathri_acotf_cr_x4` | [-π/2, π/2] | 114 / 13.4<br>(114 / 13.4) | 221 / 57.1<br>(221 / 57.1) | 221 / 57.1<br>(221 / 57.1) | 222 / 57.0<br>(223 / 56.7) |
| | All (log-uniform) | 113 / 13.5<br>(113 / 13.5) | 230 / 58.6<br>(231 / 58.6) | 230 / 58.5<br>(230 / 58.7) | 231 / 58.7<br>(231 / 58.4) |
| `mathri_acotf_cr_x8` | [-π/2, π/2] | 148 / 12.7<br>(156 / 13.2) | 280 / 33.8<br>(281 / 33.7) | 280 / 33.9<br>(283 / 34.0) | 290 / 34.8<br>(291 / 34.8) |
| | All (log-uniform) | 148 / 12.5<br>(148 / 12.6) | 292 / 35.4<br>(292 / 35.5) | 292 / 35.7<br>(293 / 35.5) | 301 / 36.4<br>(300 / 36.4) |
| `mathri_acotf_cr_x16` | [-π/2, π/2] | 208 / 11.1<br>(208 / 11.1) | 388 / 23.8<br>(388 / 23.8) | 388 / 23.7<br>(388 / 23.6) | 402 / 24.4<br>(399 / 24.4) |
| | All (log-uniform) | 210 / 11.4<br>(209 / 11.3) | 405 / 24.8<br>(405 / 24.8) | 405 / 24.8<br>(405 / 24.7) | 420 / 25.3<br>(418 / 25.4) |

## The programs

`acot x = atan2(±1, |x|)`, with the sign of `x` on the `1`: `atan2` never rounds the quotient `1/x`, so `acot`
keeps its accuracy, and its special values are those of `acot`. The programs (`Mathri/Special/Acot/F32/Fn.lean`,
`Mathri/Special/Acot/F64/Fn.lean`) call `atan2f_cr`, `atan2f_in` and `atan2_p0` without FMA
([atan2f.md](atan2f.md), [atan2.md](atan2.md)).

The binary32 programs add no axiom of their own: those of `atan2f` were decided for every pair of finite
nonzero binary32 (`tools/tmd_atan2f.c`), the pairs `(±1, |x|)` among them.
