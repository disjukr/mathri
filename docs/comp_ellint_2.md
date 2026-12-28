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
| `mathri_comp_ellint_2_p16` | (-1, 1) | 171 / 35.6<br>(171 / 35.6) | 171 / 36.1<br>(171 / 36.1) | 171 / 36.1<br>(171 / 36.1) | 171 / 36.2<br>(171 / 36.1) |
| | All (log-uniform) | 171 / 35.6<br>(171 / 35.6) | 171 / 36.1<br>(171 / 36.1) | 171 / 36.0<br>(171 / 36.0) | 171 / 36.0<br>(172 / 36.1) |
| `mathri_comp_ellint_2_p16_x2` | (-1, 1) | 172 / 18.7<br>(172 / 18.7) | 170 / 19.6<br>(170 / 19.7) | 170 / 19.7<br>(170 / 19.7) | 170 / 19.7<br>(170 / 19.7) |
| | All (log-uniform) | 172 / 18.7<br>(172 / 18.7) | 170 / 19.6<br>(170 / 19.7) | 170 / 19.7<br>(170 / 19.6) | 170 / 19.7<br>(170 / 19.7) |
| `mathri_comp_ellint_2_p16_x4` | (-1, 1) | 191 / 18.8<br>(192 / 18.8) | 199 / 20.4<br>(199 / 20.5) | 199 / 20.4<br>(199 / 20.4) | 199 / 20.4<br>(199 / 20.5) |
| | All (log-uniform) | 191 / 18.8<br>(191 / 18.8) | 199 / 20.4<br>(199 / 20.5) | 199 / 20.4<br>(199 / 20.4) | 199 / 20.4<br>(199 / 20.5) |
| `mathri_comp_ellint_2_p16_x8` | (-1, 1) | 197 / 16.3<br>(197 / 16.3) | 204 / 17.3<br>(204 / 17.2) | 204 / 17.3<br>(204 / 17.2) | 204 / 17.3<br>(204 / 17.2) |
| | All (log-uniform) | 197 / 16.3<br>(197 / 16.3) | 204 / 17.3<br>(204 / 17.2) | 204 / 17.3<br>(204 / 17.2) | 204 / 17.2<br>(204 / 17.2) |
| GSL `ellint_E` | (-1, 1) | 432 / 298 | 428 / 294 | 428 / 289 | 428 / 294 |
| | All (log-uniform) | 421 / 287 | 416 / 277 | 417 / 278 | 416 / 283 |
| Cephes `ellpef` | (-1, 1) | 103 / 56.1 | 103 / 53.4 | 103 / 53.4 | 103 / 57.2 |
| | All (log-uniform) | 97.0 / 42.2 | 98.1 / 38.2 | 14.5 / 13.6 | 98.1 / 38.3 |
| `mathri_comp_ellint_2f_p0` | (-1, 1) | 179 / 40.7<br>(178 / 40.7) | 257 / 262<br>(256 / 259) | 257 / 259<br>(256 / 259) | 257 / 260<br>(257 / 257) |
| | All (log-uniform) | 178 / 40.5<br>(178 / 40.8) | 257 / 261<br>(256 / 259) | 257 / 259<br>(256 / 259) | 257 / 259<br>(256 / 257) |
| `mathri_comp_ellint_2f_p0_x4` | (-1, 1) | 182 / 18.6<br>(182 / 18.6) | 262 / 65.1<br>(261 / 65.1) | 260 / 65.5<br>(260 / 65.2) | 261 / 65.2<br>(261 / 65.1) |
| | All (log-uniform) | 182 / 18.5<br>(182 / 18.5) | 260 / 65.0<br>(260 / 65.2) | 260 / 65.2<br>(260 / 65.0) | 260 / 65.1<br>(261 / 65.1) |
| `mathri_comp_ellint_2f_p0_x8` | (-1, 1) | 208 / 16.6<br>(208 / 16.5) | 301 / 36.5<br>(301 / 36.5) | 301 / 36.6<br>(301 / 36.6) | 301 / 36.6<br>(301 / 36.6) |
| | All (log-uniform) | 208 / 16.6<br>(208 / 16.5) | 300 / 36.5<br>(301 / 36.6) | 301 / 36.6<br>(301 / 36.5) | 301 / 36.5<br>(301 / 36.6) |
| `mathri_comp_ellint_2f_p0_x16` | (-1, 1) | 286 / 16.1<br>(287 / 16.1) | 385 / 23.6<br>(383 / 23.5) | 384 / 23.6<br>(384 / 23.5) | 385 / 23.6<br>(385 / 23.6) |
| | All (log-uniform) | 287 / 16.1<br>(287 / 16.1) | 384 / 23.6<br>(384 / 23.6) | 385 / 23.5<br>(385 / 23.6) | 384 / 23.6<br>(385 / 23.6) |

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
