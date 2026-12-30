# `mathri_comp_ellint_2f_*` and `mathri_comp_ellint_2_*`

`E(k) = ∫₀^{π/2} √(1 - k² sin²θ) dθ`, the complete elliptic integral of the second kind of the modulus `k`
(`Mathri.Real.ellE`; C++'s `std::comp_ellint_2`): even, from `π/2` at `0` down to `1` at `±1`. `±1` give exactly `1`;
`|k| > 1`, `±∞` and NaN give NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_comp_ellint_2f_p0` | within 1 ulp | `Mathri.Special.CompEllint2.F32.P0.Gen.certified` |
| `mathri_comp_ellint_2_p16` | within 2^16 ulp | `Mathri.Special.CompEllint2.F64.P16.Gen.certified` |

No axiom, no FMA: one program of each serves both ladders.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `ellint_E` | (-1, 1) | 415 / 288 | 428 / 311 | 428 / 311 | 428 / 311 |
| | All (log-uniform) | 403 / 277 | 419 / 300 | 417 / 301 | 417 / 300 |
| Cephes `ellpe` | (-1, 1) | 104 / 68.3 | 104 / 65.3 | 104 / 66.0 | 104 / 65.0 |
| | All (log-uniform) | 97.4 / 60.1 | 92.7 / 51.1 | 10.3 / 10.2 | 94.7 / 51.0 |
| `mathri_comp_ellint_2_p16` | (-1, 1) | 170 / 35.6<br>(170 / 35.6) | 171 / 36.4<br>(171 / 36.4) | 171 / 36.4<br>(171 / 36.4) | 171 / 36.4<br>(171 / 36.4) |
| | All (log-uniform) | 170 / 35.6<br>(170 / 35.6) | 171 / 36.4<br>(171 / 36.4) | 171 / 36.4<br>(171 / 36.4) | 171 / 36.4<br>(171 / 36.4) |
| `mathri_comp_ellint_2_p16_x2` | (-1, 1) | 171 / 18.9<br>(175 / 18.9) | 170 / 19.8<br>(171 / 19.8) | 170 / 19.8<br>(171 / 19.8) | 170 / 19.8<br>(171 / 19.8) |
| | All (log-uniform) | 171 / 18.8<br>(175 / 18.9) | 170 / 19.8<br>(171 / 19.9) | 170 / 19.8<br>(171 / 19.8) | 170 / 19.8<br>(171 / 19.8) |
| `mathri_comp_ellint_2_p16_x4` | (-1, 1) | 191 / 18.2<br>(191 / 18.2) | 200 / 20.2<br>(200 / 20.1) | 200 / 20.2<br>(199 / 20.2) | 199 / 20.2<br>(200 / 20.2) |
| | All (log-uniform) | 191 / 18.2<br>(191 / 18.2) | 200 / 20.2<br>(200 / 20.1) | 200 / 20.2<br>(200 / 20.1) | 200 / 20.2<br>(199 / 20.2) |
| `mathri_comp_ellint_2_p16_x8` | (-1, 1) | 197 / 15.8<br>(197 / 15.7) | 205 / 16.7<br>(205 / 16.7) | 205 / 16.7<br>(205 / 16.7) | 205 / 16.7<br>(205 / 16.7) |
| | All (log-uniform) | 197 / 15.8<br>(197 / 15.8) | 205 / 16.7<br>(205 / 16.7) | 205 / 16.7<br>(205 / 16.7) | 205 / 16.7<br>(205 / 16.7) |
| GSL `ellint_E` | (-1, 1) | 432 / 298 | 428 / 294 | 428 / 289 | 428 / 294 |
| | All (log-uniform) | 421 / 287 | 416 / 277 | 417 / 278 | 416 / 283 |
| Cephes `ellpef` | (-1, 1) | 103 / 56.1 | 103 / 53.4 | 103 / 53.4 | 103 / 57.2 |
| | All (log-uniform) | 97.0 / 42.2 | 98.1 / 38.2 | 14.5 / 13.6 | 98.1 / 38.3 |
| `mathri_comp_ellint_2f_p0` | (-1, 1) | 177 / 40.2<br>(177 / 40.2) | 256 / 263<br>(256 / 263) | 256 / 263<br>(256 / 263) | 256 / 263<br>(256 / 260) |
| | All (log-uniform) | 177 / 40.2<br>(177 / 40.3) | 256 / 262<br>(256 / 260) | 256 / 262<br>(256 / 263) | 256 / 262<br>(256 / 263) |
| `mathri_comp_ellint_2f_p0_x4` | (-1, 1) | 181 / 17.9<br>(181 / 17.9) | 262 / 66.0<br>(262 / 66.0) | 262 / 65.9<br>(262 / 66.1) | 262 / 66.0<br>(262 / 66.0) |
| | All (log-uniform) | 181 / 17.9<br>(181 / 18.0) | 262 / 66.0<br>(262 / 66.0) | 262 / 66.0<br>(262 / 66.0) | 262 / 66.0<br>(262 / 66.1) |
| `mathri_comp_ellint_2f_p0_x8` | (-1, 1) | 209 / 16.1<br>(208 / 16.0) | 302 / 36.8<br>(302 / 36.8) | 302 / 36.8<br>(302 / 36.8) | 303 / 36.9<br>(302 / 36.8) |
| | All (log-uniform) | 209 / 16.1<br>(208 / 16.0) | 302 / 36.9<br>(302 / 36.8) | 302 / 36.8<br>(302 / 36.8) | 302 / 36.8<br>(302 / 36.8) |
| `mathri_comp_ellint_2f_p0_x16` | (-1, 1) | 279 / 15.4<br>(280 / 15.4) | 382 / 23.5<br>(382 / 23.7) | 382 / 23.6<br>(382 / 23.6) | 382 / 23.6<br>(382 / 23.6) |
| | All (log-uniform) | 279 / 15.4<br>(280 / 15.4) | 382 / 23.5<br>(382 / 23.6) | 382 / 23.5<br>(382 / 23.6) | 383 / 23.6<br>(382 / 23.6) |

## The transformation

`Mathri/Special/Real/AgmIntegralE.lean`, with `J(a, b) = ∫₀^{π/2} √(a²cos²θ + b²sin²θ) dθ` and `I` the integral of the
reciprocal ([comp_ellint_1.md](comp_ellint_1.md)): the same substitution gives

    2·J((a + b)/2, √(ab)) = J(a, b) + ab·I(a, b)        (gaussJ_step)

where the integral left over is that of a derivative, of `sin θ·cos θ/√D`, zero at both ends. `I` is the same for
every pair of the iteration, so the defect `v = (a² + b²)/4 - J/(2I)` satisfies

    v(a, b) = (a - b)²/8 + 2·v((a + b)/2, √(ab))         (defR_step)
    0 ≤ v(a, b) ≤ (a - b)²/4                             (defR_bounds)

and `E(k) = K(k)·(1 - k²/2 - 2·v(1, √(1 - k²)))` (`ellE_eq`).

## The programs

`Mathri/Special/CompEllint2/F64/Fn.lean`: seven terms `(aⱼ - bⱼ)²/8`, summed from the last with a doubling at each
(`itW`), times the `K` of `comp_ellint_1_p5`. The binary32 program (`Mathri.IR.via64`) runs it on the binary32
argument and rounds once.

The binary64 bound is far from what the program does. The proof charges a relative error of `δ` in a pair as
`2.6·δ` in its defect (`defR_perturb`), at the weight `2^j` of the pair: about `2060·2^-53` for the sum, and up to 26
times that after the factor `K` (`eV_rel`). In truth the effect of `δ` is proportional to `aⱼ - bⱼ`, which vanishes
quadratically: over two million arguments the largest error seen was about 12 ulp, near `±1`, where `1 - W` cancels.

Outside round-to-nearest, `_p16` runs its own program in the caller's mode, within `2^16` ulp with no axiom ([`AnyMode/NoFma.lean`](../Mathri/Special/CompEllint2/F64/AnyMode/NoFma.lean)).
