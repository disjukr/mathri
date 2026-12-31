# `mathri_softmax2f_*`: binary32 `softmax2`

`softmax2(x, y) = e^x/(e^x + e^y)`, the first component of the softmax of two values, for every pair
of finite inputs. The infinite inputs take the limits: `x = +∞` or `y = -∞` gives `1`, `x = -∞` or
`y = +∞` gives `+0`; two equal infinities have no limit and give NaN, as does a NaN.

There is no `_cr` and no `_in`: they would rest on a search of the hard cases over the 2<sup>64</sup>
pairs of inputs, which nobody has run.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_softmax2f_p0` | [-π/2, π/2]² | 58.3 / 7.4<br>(65.3 / 9.0) | 144 / 144<br>(149 / 150) | 144 / 144<br>(149 / 150) | 144 / 144<br>(149 / 150) |
| | All (log-uniform) | 58.3 / 7.4<br>(65.3 / 9.0) | 144 / 144<br>(149 / 150) | 144 / 144<br>(149 / 150) | 144 / 144<br>(149 / 150) |
| `mathri_softmax2f_p0_x4` | [-π/2, π/2]² | 68.4 / 5.6<br>(75.7 / 6.7) | 151 / 39.0<br>(159 / 41.1) | 151 / 39.0<br>(159 / 41.1) | 151 / 39.0<br>(159 / 41.1) |
| | All (log-uniform) | 68.3 / 5.6<br>(75.7 / 6.8) | 151 / 39.0<br>(159 / 41.1) | 151 / 39.0<br>(159 / 41.1) | 151 / 39.0<br>(159 / 41.1) |
| `mathri_softmax2f_p0_x8` | [-π/2, π/2]² | 95.6 / 5.5<br>(106 / 6.8) | 190 / 22.6<br>(200 / 24.3) | 190 / 22.6<br>(200 / 24.3) | 190 / 22.6<br>(200 / 24.3) |
| | All (log-uniform) | 95.4 / 5.5<br>(106 / 6.8) | 190 / 22.6<br>(200 / 24.4) | 190 / 22.6<br>(200 / 24.4) | 190 / 22.6<br>(200 / 24.3) |
| `mathri_softmax2f_p0_x16` | [-π/2, π/2]² | 120 / 5.5<br>(131 / 6.2) | 230 / 13.8<br>(236 / 14.3) | 229 / 13.8<br>(236 / 14.3) | 230 / 13.8<br>(236 / 14.3) |
| | All (log-uniform) | 119 / 5.5<br>(131 / 6.2) | 230 / 13.8<br>(236 / 14.2) | 230 / 13.9<br>(236 / 14.3) | 230 / 13.8<br>(236 / 14.3) |

## `mathri_softmax2f_p0`

Within one ulp, with no axiom (`Mathri/Special/Softmax2/F32/Fn.lean`, proof `P0/Spec.lean`). In binary64,

    d = RN(y - x), clamped to [-200, 200]
    R = 1/(1 + exp(d))

rounded once to binary32. `exp` is the body of `mathri_exp_p1`, within 2 ulp; without FMA, of its
FMA-free variant.

With `D = y - x` the result is `s = 1/(1 + e^D)`:

* `d` is `D` within `2^-44`, which moves `s` by at most `2^-43·s`; beyond the clamp both are past
  `±199`, where `s` is within `2^-199` of 0 or 1 (`sg_clamp`);
* `exp`, the sum and the quotient add less than `2^-48·s` (`sm2_div`).

So `R` is within `2^-26·s + 2^-152` of `s`, less than half an ulp, and the last rounding ends within
one (`Mathri.F32.rnd_close`), in the subnormal range too.

Outside round-to-nearest, `mathri_softmax2f_p0` runs `mathri_softmax2f_p0_any`: the same program with `exp`'s table and polynomial of every mode, in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Softmax2/F32/P0/Any.lean)).
