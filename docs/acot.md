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
| `mathri_acotf_cr` | [-π/2, π/2] | 103 / 19.4<br>(103 / 19.4) | 221 / 216<br>(218 / 217) | 218 / 216<br>(218 / 217) | 228 / 226<br>(227 / 226) |
| | All (log-uniform) | 96.5 / 35.0<br>(96.6 / 34.6) | 211 / 210<br>(212 / 210) | 211 / 211<br>(211 / 211) | 221 / 220<br>(221 / 220) |
| `mathri_acotf_cr_x4` | [-π/2, π/2] | 114 / 13.4<br>(114 / 13.4) | 222 / 57.2<br>(224 / 57.2) | 222 / 57.2<br>(223 / 57.4) | 225 / 57.4<br>(223 / 57.3) |
| | All (log-uniform) | 113 / 13.5<br>(113 / 13.5) | 228 / 58.4<br>(228 / 58.4) | 228 / 58.4<br>(228 / 58.0) | 230 / 58.2<br>(229 / 58.2) |
| `mathri_acotf_cr_x8` | [-π/2, π/2] | 151 / 12.9<br>(148 / 12.8) | 281 / 34.1<br>(280 / 34.1) | 282 / 34.2<br>(280 / 34.1) | 289 / 35.1<br>(288 / 35.1) |
| | All (log-uniform) | 148 / 12.6<br>(147 / 12.6) | 287 / 35.0<br>(287 / 34.9) | 288 / 35.1<br>(289 / 35.0) | 296 / 35.9<br>(296 / 35.7) |
| `mathri_acotf_cr_x16` | [-π/2, π/2] | 208 / 11.1<br>(209 / 11.2) | 385 / 23.5<br>(386 / 23.7) | 384 / 23.3<br>(384 / 23.4) | 396 / 24.1<br>(396 / 24.1) |
| | All (log-uniform) | 210 / 11.4<br>(210 / 11.7) | 400 / 24.4<br>(401 / 24.4) | 397 / 24.4<br>(397 / 24.3) | 409 / 24.9<br>(411 / 24.9) |

## The programs

`acot x = atan2(±1, |x|)`, with the sign of `x` on the `1`: `atan2` never rounds the quotient `1/x`, so `acot`
keeps its accuracy, and its special values are those of `acot`. The programs (`Mathri/Special/Acot/F32/Fn.lean`,
`Mathri/Special/Acot/F64/Fn.lean`) call `atan2f_cr`, `atan2f_in` and `atan2_p0` without FMA
([atan2f.md](atan2f.md), [atan2.md](atan2.md)).

The binary32 programs add no axiom of their own: those of `atan2f` were decided for every pair of finite
nonzero binary32 (`tools/tmd_atan2f.c`), the pairs `(±1, |x|)` among them.
