# `mathri_invgdf_*`: the inverse Gudermannian function

`gd⁻¹ x = arsinh(tan x)` for `|x| < π/2` (`Mathri.Special.Invgd.invgd`), the inverse of [`gd`](gd.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_invgdf_p0` | (-π/2, π/2) | 169 / 42.6<br>(169 / 42.5) | 249 / 249<br>(248 / 249) | 249 / 250<br>(248 / 248) | 249 / 250<br>(248 / 248) |
| | All (log-uniform) | 35.3 / 8.8<br>(35.4 / 8.8) | 117 / 117<br>(117 / 117) | 117 / 117<br>(117 / 117) | 117 / 117<br>(117 / 117) |
| `mathri_invgdf_p0_x4` | (-π/2, π/2) | 198 / 27.0<br>(197 / 27.1) | 283 / 71.0<br>(282 / 70.7) | 283 / 71.1<br>(283 / 70.7) | 283 / 71.2<br>(282 / 70.8) |
| | All (log-uniform) | 89.1 / 11.7<br>(88.8 / 11.7) | 173 / 43.2<br>(173 / 43.1) | 173 / 43.0<br>(173 / 43.1) | 171 / 42.7<br>(173 / 43.1) |
| `mathri_invgdf_p0_x8` | (-π/2, π/2) | 251 / 24.4<br>(250 / 24.4) | 342 / 42.4<br>(341 / 42.5) | 341 / 42.4<br>(341 / 42.5) | 341 / 42.5<br>(341 / 42.5) |
| | All (log-uniform) | 174 / 16.9<br>(174 / 16.9) | 267 / 32.5<br>(267 / 32.5) | 267 / 32.4<br>(268 / 32.4) | 267 / 32.4<br>(267 / 32.4) |
| `mathri_invgdf_p0_x16` | (-π/2, π/2) | 446 / 25.5<br>(446 / 25.6) | 553 / 33.9<br>(553 / 33.9) | 553 / 33.8<br>(553 / 33.9) | 553 / 33.8<br>(552 / 33.9) |
| | All (log-uniform) | 380 / 21.4<br>(381 / 21.5) | 486 / 29.8<br>(488 / 29.7) | 487 / 29.7<br>(488 / 29.8) | 486 / 29.8<br>(487 / 29.8) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_invgdf_p0` | faithful (within an ulp), in round-to-nearest (in every mode, see below) | no axiom |
| `mathri_invgdf_pN` | run `mathri_invgdf_p0` | |

`±0` gives `±0`. Every input outside `(-π/2, π/2)` gives NaN: no binary32 is `±π/2`, and the greatest below `π/2` is `0x1.921fb4p0`. The program runs its kernels on FMAs; the FMA-free ladder has the same program on the FMA-free kernels. There is no `_cr` (no search of the hardest cases has been run), no `_in` and no binary64 function yet.

## The program

On `a = |x|`, in binary64, rounded once to binary32 with the sign of `x` (`Mathri/Special/Invgd/F32/P0/Fn.lean`):

    a ≤ 2^-12      a                                     gd⁻¹ a = a + a³/6 + …
    otherwise      t = |tan x|                           the reduction and the table of tanf, with or without FMA, as the ladder has it
                   log(1 + (t + t²/(1 + √(1 + t²))))     arsinh t, the kernel of asinhf

`t` is within `2^-35·tan a`: no binary32 is close enough to `π/2` for the error of the reduction to matter. A relative change `δ` of `t` changes `arsinh t` by a relative `3δ` at most, so that the kernel is within `2^-25` relatively (`Mathri.Special.Invgd.igK_spec`).

Outside round-to-nearest `mathri_invgdf_p0` runs `mathri_invgdf_p0_any` (`Mathri/Special/Invgd/F32/P0/Any.lean`), without a change of the mode: the same kernel in binary64 in the caller's mode, without FMA, rounded to binary32 on its words, within an ulp in every mode with no axiom (`Mathri.Special.Invgd.F32.P0.Any.anyFn_spec`).

## Tests

`tests/ext_invgd.c` compares the function with MPFR (`tools/check_ext.py`).
