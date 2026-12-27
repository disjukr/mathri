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
| `mathri_acot_p0` | [-π/2, π/2] | 123 / 26.2<br>(122 / 25.9) | 205 / 205<br>(205 / 206) | 206 / 205<br>(205 / 206) | 206 / 205<br>(205 / 206) |
| | All (log-uniform) | 34.7 / 23.6<br>(35.1 / 23.3) | 121 / 124<br>(121 / 124) | 121 / 124<br>(121 / 124) | 121 / 124<br>(120 / 124) |
| `mathri_acot_p0_x2` | [-π/2, π/2] | 127 / 24.2<br>(127 / 24.3) | 208 / 105<br>(208 / 105) | 209 / 105<br>(209 / 105) | 209 / 105<br>(208 / 105) |
| | All (log-uniform) | 69.2 / 21.1<br>(69.3 / 21.1) | 149 / 76.8<br>(149 / 76.7) | 149 / 76.5<br>(148 / 76.7) | 148 / 76.8<br>(149 / 76.7) |
| `mathri_acot_p0_x4` | [-π/2, π/2] | 174 / 23.9<br>(174 / 23.8) | 264 / 64.8<br>(264 / 64.8) | 264 / 64.7<br>(264 / 64.6) | 264 / 64.8<br>(265 / 64.7) |
| | All (log-uniform) | 113 / 16.8<br>(113 / 16.9) | 202 / 47.4<br>(200 / 47.3) | 201 / 47.1<br>(201 / 47.4) | 200 / 47.2<br>(201 / 47.2) |
| `mathri_acot_p0_x8` | [-π/2, π/2] | 224 / 23.2<br>(224 / 23.2) | 340 / 41.4<br>(340 / 41.4) | 339 / 41.3<br>(339 / 41.6) | 339 / 41.5<br>(338 / 41.5) |
| | All (log-uniform) | 172 / 18.8<br>(172 / 18.8) | 272 / 32.5<br>(272 / 32.6) | 272 / 32.5<br>(272 / 32.4) | 273 / 32.5<br>(272 / 32.6) |
| `mathri_acotf_cr` | [-π/2, π/2] | 103 / 19.5<br>(102 / 19.5) | 217 / 216<br>(217 / 216) | 218 / 216<br>(218 / 216) | 227 / 226<br>(226 / 225) |
| | All (log-uniform) | 96.9 / 34.9<br>(96.1 / 34.7) | 211 / 210<br>(211 / 210) | 211 / 211<br>(211 / 210) | 221 / 220<br>(221 / 220) |
| `mathri_acotf_cr_x4` | [-π/2, π/2] | 114 / 13.4<br>(115 / 13.5) | 221 / 56.2<br>(221 / 56.2) | 220 / 56.6<br>(222 / 56.2) | 221 / 55.8<br>(224 / 56.8) |
| | All (log-uniform) | 113 / 13.5<br>(113 / 13.5) | 230 / 58.6<br>(229 / 58.3) | 230 / 58.5<br>(230 / 58.6) | 231 / 58.5<br>(231 / 58.8) |
| `mathri_acotf_cr_x8` | [-π/2, π/2] | 154 / 13.0<br>(152 / 12.8) | 279 / 33.9<br>(278 / 34.0) | 281 / 34.0<br>(281 / 34.1) | 289 / 34.9<br>(286 / 34.9) |
| | All (log-uniform) | 148 / 12.5<br>(148 / 12.6) | 290 / 35.5<br>(291 / 35.3) | 293 / 35.7<br>(292 / 35.7) | 300 / 36.4<br>(301 / 36.4) |
| `mathri_acotf_cr_x16` | [-π/2, π/2] | 209 / 11.2<br>(210 / 11.7) | 388 / 23.8<br>(389 / 23.8) | 382 / 23.5<br>(389 / 23.7) | 399 / 24.1<br>(403 / 24.4) |
| | All (log-uniform) | 210 / 11.3<br>(210 / 11.5) | 405 / 24.9<br>(407 / 25.0) | 405 / 24.8<br>(407 / 24.9) | 420 / 25.4<br>(419 / 25.4) |

## The programs

`acot x = atan2(±1, |x|)`, with the sign of `x` on the `1`: `atan2` never rounds the quotient `1/x`, so `acot`
keeps its accuracy, and its special values are those of `acot`. The programs (`Mathri/Special/Acot/F32/Fn.lean`,
`Mathri/Special/Acot/F64/Fn.lean`) call `atan2f_cr`, `atan2f_in` and `atan2_p0` without FMA
([atan2f.md](atan2f.md), [atan2.md](atan2.md)).

The binary32 programs add no axiom of their own: those of `atan2f` were decided for every pair of finite
nonzero binary32 (`tools/tmd_atan2f.c`), the pairs `(±1, |x|)` among them.
