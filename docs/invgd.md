# `mathri_invgdf_*`: the inverse Gudermannian function

`gd⁻¹ x = arsinh(tan x)` for `|x| < π/2` (`Mathri.Special.Invgd.invgd`), the inverse of [`gd`](gd.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_invgdf_p0` | (-π/2, π/2) | 168 / 43.0<br>(169 / 43.2) | 254 / 256<br>(254 / 256) | 254 / 256<br>(254 / 256) | 254 / 256<br>(254 / 256) |
| | All (log-uniform) | 35.8 / 8.9<br>(35.9 / 8.9) | 116 / 116<br>(115 / 116) | 116 / 116<br>(116 / 117) | 116 / 116<br>(115 / 116) |
| `mathri_invgdf_p0_x4` | (-π/2, π/2) | 199 / 29.0<br>(198 / 28.9) | 280 / 70.4<br>(280 / 70.3) | 279 / 70.2<br>(279 / 70.2) | 279 / 70.3<br>(279 / 70.1) |
| | All (log-uniform) | 88.3 / 12.0<br>(89.0 / 12.0) | 169 / 42.5<br>(171 / 42.7) | 170 / 42.6<br>(170 / 42.8) | 170 / 42.7<br>(170 / 42.5) |
| `mathri_invgdf_p0_x8` | (-π/2, π/2) | 257 / 23.9<br>(257 / 23.9) | 347 / 42.6<br>(348 / 42.5) | 348 / 42.6<br>(347 / 42.5) | 347 / 42.5<br>(346 / 42.5) |
| | All (log-uniform) | 176 / 16.4<br>(177 / 16.6) | 267 / 32.3<br>(268 / 32.2) | 267 / 32.3<br>(267 / 32.2) | 268 / 32.3<br>(268 / 32.2) |
| `mathri_invgdf_p0_x16` | (-π/2, π/2) | 367 / 21.1<br>(367 / 21.2) | 471 / 28.8<br>(469 / 28.8) | 471 / 28.7<br>(471 / 28.8) | 471 / 28.7<br>(471 / 28.8) |
| | All (log-uniform) | 321 / 18.4<br>(322 / 18.5) | 428 / 26.1<br>(426 / 26.1) | 428 / 25.8<br>(428 / 26.0) | 428 / 25.9<br>(426 / 26.1) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_invgdf_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_invgdf_pN` | run `mathri_invgdf_p0` | |

`±0` gives `±0`. Every input outside `(-π/2, π/2)` gives NaN: no binary32 is `±π/2`, and the greatest below `π/2` is `0x1.921fb4p0`. The program has no FMA: the same code serves both ladders. There is no `_cr` (no search of the hardest cases has been run), no `_in` and no binary64 function yet.

## The program

On `a = |x|`, in binary64, rounded once to binary32 with the sign of `x` (`Mathri/Special/Invgd/F32/P0/Fn.lean`):

    a ≤ 2^-12      a                                     gd⁻¹ a = a + a³/6 + …
    otherwise      t = |tan x|                           the reduction and the table of tanf, without FMA
                   log(1 + (t + t²/(1 + √(1 + t²))))     arsinh t, the kernel of asinhf

`t` is within `2^-35·tan a`: no binary32 is close enough to `π/2` for the error of the reduction to matter. A relative change `δ` of `t` changes `arsinh t` by a relative `3δ` at most, so that the kernel is within `2^-25` relatively (`Mathri.Special.Invgd.igK_spec`).

## Tests

`tests/ext_invgd.c` compares the function with MPFR (`tools/check_ext.py`).
