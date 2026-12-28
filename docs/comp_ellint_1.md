# `mathri_comp_ellint_1f_*` and `mathri_comp_ellint_1_*`

`K(k) = ∫₀^{π/2} dθ/√(1 - k² sin²θ)`, the complete elliptic integral of the first kind of the modulus `k`
(`Mathri.Real.ellK`; C++'s `std::comp_ellint_1`): even, `π/2` at `0`, with a logarithmic pole at `±1`. `±1` give
`+∞`; `|k| > 1`, `±∞` and NaN give NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_comp_ellint_1f_p0` | within 1 ulp | `Mathri.Special.CompEllint1.F32.P0.Gen.certified` |
| `mathri_comp_ellint_1_p5` | within 32 ulp | `Mathri.Special.CompEllint1.F64.P5.Gen.certified` |

No axiom, no FMA: one program of each serves both ladders.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `ellint_K` | (-1, 1) | 263 / 142 | 263 / 148 | 263 / 148 | 262 / 148 |
| | All (log-uniform) | 256 / 134 | 255 / 140 | 256 / 140 | 255 / 140 |
| Cephes `ellpk` | (-1, 1) | 104 / 68.0 | 105 / 66.1 | 105 / 66.0 | 105 / 67.9 |
| | All (log-uniform) | 95.6 / 57.3 | 90.2 / 52.0 | 9.0 / 9.1 | 92.8 / 51.0 |
| `mathri_comp_ellint_1_p5` | (-1, 1) | 160 / 31.0<br>(160 / 31.0) | 160 / 29.1<br>(160 / 29.2) | 160 / 29.1<br>(160 / 29.0) | 160 / 29.1<br>(160 / 29.1) |
| | All (log-uniform) | 160 / 31.0<br>(160 / 31.0) | 160 / 29.1<br>(160 / 29.0) | 160 / 29.1<br>(160 / 29.1) | 160 / 29.1<br>(160 / 29.1) |
| `mathri_comp_ellint_1_p5_x2` | (-1, 1) | 160 / 14.4<br>(160 / 14.5) | 160 / 16.1<br>(160 / 16.1) | 160 / 16.1<br>(160 / 16.1) | 160 / 16.1<br>(160 / 16.1) |
| | All (log-uniform) | 160 / 14.4<br>(160 / 14.5) | 160 / 16.1<br>(160 / 16.1) | 160 / 16.1<br>(160 / 16.1) | 160 / 16.1<br>(160 / 16.1) |
| `mathri_comp_ellint_1_p5_x4` | (-1, 1) | 180 / 14.8<br>(180 / 14.6) | 187 / 14.6<br>(188 / 14.6) | 188 / 14.6<br>(188 / 14.7) | 187 / 14.6<br>(187 / 14.6) |
| | All (log-uniform) | 180 / 14.5<br>(180 / 14.6) | 187 / 14.6<br>(187 / 14.7) | 188 / 14.6<br>(187 / 14.7) | 187 / 14.6<br>(187 / 14.6) |
| `mathri_comp_ellint_1_p5_x8` | (-1, 1) | 181 / 10.9<br>(181 / 10.9) | 188 / 11.6<br>(188 / 11.6) | 188 / 11.6<br>(188 / 11.6) | 188 / 11.6<br>(188 / 11.6) |
| | All (log-uniform) | 181 / 10.9<br>(181 / 11.0) | 188 / 11.6<br>(188 / 11.6) | 188 / 11.6<br>(188 / 11.6) | 188 / 11.6<br>(188 / 11.6) |
| GSL `ellint_K` | (-1, 1) | 270 / 140 | 268 / 132 | 269 / 132 | 268 / 132 |
| | All (log-uniform) | 265 / 133 | 261 / 123 | 262 / 123 | 263 / 123 |
| Cephes `ellpkf` | (-1, 1) | 104 / 57.1 | 103 / 58.2 | 103 / 56.5 | 103 / 58.5 |
| | All (log-uniform) | 97.7 / 43.2 | 97.9 / 44.3 | 13.8 / 13.2 | 97.9 / 45.3 |
| `mathri_comp_ellint_1f_p0` | (-1, 1) | 166 / 33.0<br>(166 / 33.0) | 245 / 246<br>(245 / 246) | 245 / 246<br>(245 / 246) | 245 / 246<br>(245 / 246) |
| | All (log-uniform) | 166 / 33.0<br>(166 / 33.0) | 245 / 246<br>(245 / 246) | 245 / 246<br>(245 / 246) | 246 / 245<br>(245 / 246) |
| `mathri_comp_ellint_1f_p0_x4` | (-1, 1) | 170 / 13.9<br>(170 / 13.9) | 252 / 64.3<br>(252 / 64.2) | 252 / 64.2<br>(252 / 64.2) | 252 / 64.3<br>(252 / 64.3) |
| | All (log-uniform) | 170 / 13.9<br>(170 / 13.9) | 252 / 64.3<br>(252 / 64.3) | 252 / 64.3<br>(252 / 64.2) | 252 / 63.6<br>(252 / 64.2) |
| `mathri_comp_ellint_1f_p0_x8` | (-1, 1) | 192 / 12.5<br>(193 / 11.2) | 287 / 35.8<br>(289 / 35.0) | 287 / 34.7<br>(290 / 34.9) | 293 / 35.7<br>(288 / 35.0) |
| | All (log-uniform) | 193 / 11.1<br>(193 / 11.3) | 287 / 34.8<br>(290 / 35.8) | 287 / 35.9<br>(289 / 34.9) | 293 / 35.9<br>(289 / 35.0) |
| `mathri_comp_ellint_1f_p0_x16` | (-1, 1) | 198 / 11.0<br>(198 / 11.2) | 300 / 18.2<br>(301 / 18.2) | 300 / 18.3<br>(301 / 18.2) | 300 / 18.2<br>(301 / 18.2) |
| | All (log-uniform) | 198 / 11.1<br>(198 / 11.1) | 300 / 18.2<br>(301 / 18.2) | 301 / 18.2<br>(302 / 18.2) | 300 / 18.2<br>(302 / 18.3) |

## Gauss's theorem

Mathlib has the arithmetic-geometric mean but not its integral, so `Mathri/Special/Real/AgmIntegral.lean` proves

    ∫₀^{π/2} dθ/√(a²cos²θ + b²sin²θ) = π/(2·agm(a, b))        (gaussI_eq)

by Landen's substitution `tan(φ - θ) = (b/a)·tan θ`, in a form without a pole:

    φ = 2θ - arctan((a - b)·sin θ·cos θ/(a cos²θ + b sin²θ))

It carries `[0, π/2]` onto `[0, π]` and the integral of `(a, b)` to that of `((a + b)/2, √(ab))`
(`gaussI_step`). Along the iteration the integral is constant and lies between `π/2` over the larger and `π/2` over
the smaller of the two, which meet. With `(a, b) = (1, √(1 - k²))` that is `K(k)` (`ellK_eq`).

## The programs

`Mathri/Special/CompEllint1/F64/Fn.lean`:

    b = √((1 - k)(1 + k))                      within 4.01·2^-53, relative (comp_near)
    m = agm(1, b)                              7 steps and an arithmetic mean ([agm.md](agm.md)), 21·2^-53 (itK_ok)
    K = RN(π/2)/m                              24·2^-53 in all (kV_rel)

The factors `1 - k` and `1 + k` keep the relative accuracy near the poles, where `1 - k²` would lose it. The number of
steps is fixed for the worst `b`, `2^-26.5`. The binary32 program (`Mathri.IR.via64`) runs this one on the binary32
argument and rounds once.

Outside round-to-nearest, `_p5` runs its own program in the caller's mode, within 32 ulp with no axiom ([`AnyMode/NoFma.lean`](../Mathri/Special/CompEllint1/F64/AnyMode/NoFma.lean)).
