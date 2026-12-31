# `mathri_logcoshf_*`: `log(cosh x)`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_lncosh` | [-π/2, π/2] | 131 / 34.2 | 131 / 34.4 | 131 / 34.2 | 131 / 34.3 |
| | All (log-uniform) | 70.0 / 30.7 | 69.8 / 30.1 | 70.1 / 30.4 | 70.0 / 30.0 |
| `mathri_logcoshf_p0` | [-π/2, π/2] | 132 / 37.6<br>(132 / 37.3) | 145 / 37.8<br>(144 / 37.8) | 145 / 37.8<br>(144 / 37.8) | 145 / 37.8<br>(144 / 37.8) |
| | All (log-uniform) | 50.7 / 19.9<br>(50.7 / 20.0) | 67.6 / 36.7<br>(67.6 / 36.7) | 67.6 / 36.7<br>(67.6 / 36.7) | 67.6 / 36.7<br>(67.6 / 36.8) |
| `mathri_logcoshf_p0_x4` | [-π/2, π/2] | 180 / 28.5<br>(180 / 28.6) | 191 / 32.3<br>(194 / 33.0) | 191 / 32.2<br>(194 / 33.1) | 191 / 32.3<br>(194 / 33.1) |
| | All (log-uniform) | 84.4 / 9.8<br>(84.3 / 9.8) | 111 / 18.4<br>(112 / 18.7) | 111 / 18.4<br>(112 / 18.6) | 111 / 18.4<br>(112 / 18.7) |
| `mathri_logcoshf_p0_x8` | [-π/2, π/2] | 268 / 25.4<br>(267 / 25.2) | 295 / 28.4<br>(295 / 28.4) | 295 / 28.4<br>(295 / 28.5) | 295 / 28.3<br>(295 / 28.3) |
| | All (log-uniform) | 147 / 11.4<br>(147 / 11.4) | 194 / 17.4<br>(194 / 17.4) | 194 / 17.4<br>(194 / 17.4) | 194 / 17.3<br>(194 / 17.4) |
| `mathri_logcoshf_p0_x16` | [-π/2, π/2] | 405 / 23.1<br>(405 / 23.2) | 448 / 25.7<br>(447 / 25.7) | 448 / 25.7<br>(447 / 25.7) | 448 / 25.7<br>(447 / 25.7) |
| | All (log-uniform) | 265 / 14.2<br>(266 / 14.2) | 336 / 18.4<br>(336 / 18.5) | 335 / 18.6<br>(336 / 18.5) | 337 / 18.5<br>(337 / 18.6) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_logcoshf_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_logcoshf_pN` | run `mathri_logcoshf_p0` | |

Every finite input has a finite result. `±0` gives `+0`, `±∞` gives `+∞`, NaN gives NaN. The program runs its kernels on FMAs; the FMA-free ladder has the same program on the FMA-free kernels. There is no `_cr` (no search of the hardest cases has been run), no `_in` and no binary64 function yet.

## The program

`log(cosh a) = log(1 + sinh² a)/2`, on `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/Gd/F32/P0/Fn.lean`):

    a < 32         s = sinh a, u = s·s                   the kernel of sinhf, relatively accurate for every a
                   u < 2^-13: u·(1/2 - u/4)              log(1 + u)/2 = u/2 - u²/4 + u³/6 - …
                   otherwise: log(1 + u)/2               the kernel of asinhf
    otherwise      a - log 2                             log(1 + e^(-2a)) < 2^-24

`log(cosh a)` itself would cancel near `0`, where the result is about `a²/2`. Here every step is relatively accurate, down to `a = 2^-149`: the kernel is within `2^-25` relatively (`Mathri.Special.Gd.lcK_spec`).

Outside round-to-nearest, `mathri_logcoshf_p0` runs `mathri_logcoshf_p0_any`: the kernel in binary64 in the caller's mode, within 2<sup>-25</sup> relatively, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Mathri/Special/Logcosh/F32/P0/Any.lean`](../Mathri/Special/Logcosh/F32/P0/Any.lean)).

## Tests

`tests/ext_logcosh.c` compares the function with MPFR (`tools/check_ext.py`).
