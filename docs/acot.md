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
| `mathri_acot_p0` | [-π/2, π/2] | 123 / 26.5<br>(123 / 26.1) | 206 / 206<br>(206 / 206) | 206 / 206<br>(206 / 207) | 206 / 206<br>(206 / 206) |
| | All (log-uniform) | 34.6 / 23.6<br>(35.1 / 23.2) | 121 / 123<br>(121 / 123) | 121 / 123<br>(121 / 123) | 121 / 123<br>(121 / 123) |
| `mathri_acot_p0_x2` | [-π/2, π/2] | 127 / 24.5<br>(127 / 24.5) | 210 / 106<br>(209 / 105) | 211 / 106<br>(208 / 105) | 210 / 106<br>(209 / 105) |
| | All (log-uniform) | 69.2 / 21.5<br>(69.2 / 21.1) | 148 / 76.5<br>(148 / 76.4) | 148 / 76.5<br>(149 / 76.5) | 149 / 76.5<br>(148 / 76.6) |
| `mathri_acot_p0_x4` | [-π/2, π/2] | 169 / 21.7<br>(172 / 21.9) | 264 / 64.5<br>(263 / 64.4) | 263 / 64.5<br>(264 / 64.5) | 264 / 64.6<br>(263 / 64.5) |
| | All (log-uniform) | 113 / 16.4<br>(114 / 16.5) | 205 / 48.8<br>(204 / 49.1) | 205 / 48.8<br>(206 / 49.5) | 206 / 49.2<br>(207 / 49.1) |
| `mathri_acot_p0_x8` | [-π/2, π/2] | 227 / 21.9<br>(227 / 21.9) | 331 / 40.3<br>(332 / 40.4) | 331 / 40.2<br>(332 / 40.5) | 331 / 40.2<br>(332 / 40.4) |
| | All (log-uniform) | 170 / 17.8<br>(170 / 17.7) | 268 / 31.9<br>(269 / 32.0) | 268 / 31.9<br>(270 / 32.1) | 268 / 31.9<br>(269 / 32.1) |
| `mathri_acotf_cr` | [-π/2, π/2] | 103 / 18.9<br>(102 / 18.9) | 218 / 216<br>(217 / 216) | 218 / 217<br>(218 / 217) | 226 / 227<br>(228 / 227) |
| | All (log-uniform) | 96.3 / 34.0<br>(96.3 / 33.6) | 211 / 211<br>(211 / 210) | 212 / 211<br>(211 / 211) | 221 / 221<br>(221 / 221) |
| `mathri_acotf_cr_x4` | [-π/2, π/2] | 118 / 13.5<br>(114 / 13.2) | 220 / 56.8<br>(220 / 56.6) | 220 / 56.7<br>(220 / 56.2) | 221 / 56.4<br>(221 / 56.4) |
| | All (log-uniform) | 117 / 13.5<br>(113 / 13.2) | 227 / 57.9<br>(227 / 58.0) | 228 / 57.9<br>(227 / 57.8) | 228 / 57.7<br>(228 / 57.9) |
| `mathri_acotf_cr_x8` | [-π/2, π/2] | 148 / 12.2<br>(148 / 12.1) | 282 / 34.3<br>(282 / 34.3) | 283 / 34.5<br>(283 / 34.5) | 292 / 35.5<br>(292 / 35.5) |
| | All (log-uniform) | 149 / 12.2<br>(149 / 12.2) | 293 / 36.0<br>(293 / 35.9) | 295 / 36.2<br>(294 / 36.1) | 303 / 37.0<br>(304 / 37.0) |
| `mathri_acotf_cr_x16` | [-π/2, π/2] | 203 / 11.0<br>(205 / 11.1) | 379 / 23.2<br>(378 / 23.2) | 379 / 23.0<br>(379 / 23.0) | 390 / 23.5<br>(389 / 23.5) |
| | All (log-uniform) | 204 / 11.0<br>(205 / 11.2) | 392 / 24.2<br>(393 / 24.1) | 392 / 23.9<br>(393 / 23.9) | 402 / 24.5<br>(404 / 24.5) |

## The programs

`acot x = atan2(±1, |x|)`, with the sign of `x` on the `1`: `atan2` never rounds the quotient `1/x`, so `acot`
keeps its accuracy, and its special values are those of `acot`. The programs (`Mathri/Special/Acot/F32/Fn.lean`,
`Mathri/Special/Acot/F64/Fn.lean`) call `atan2f_cr`, `atan2f_in` and `atan2_p0` without FMA
([atan2f.md](atan2f.md), [atan2.md](atan2.md)).

The binary32 programs add no axiom of their own: those of `atan2f` were decided for every pair of finite
nonzero binary32 (`tools/tmd_atan2f.c`), the pairs `(±1, |x|)` among them.
