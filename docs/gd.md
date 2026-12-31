# `mathri_gdf_*`: the Gudermannian function

`gd x = arctan(sinh x) = 2·arctan(tanh(x/2))` (`Mathri.Special.Gd.gd`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_gdf_p0` | [-π/2, π/2] | 129 / 54.3<br>(129 / 54.3) | 211 / 214<br>(211 / 214) | 211 / 214<br>(211 / 213) | 211 / 214<br>(211 / 214) |
| | All (log-uniform) | 34.0 / 19.4<br>(34.0 / 19.3) | 118 / 119<br>(118 / 119) | 118 / 119<br>(118 / 119) | 118 / 119<br>(118 / 119) |
| `mathri_gdf_p0_x4` | [-π/2, π/2] | 162 / 24.1<br>(162 / 24.1) | 247 / 63.3<br>(249 / 63.6) | 247 / 63.2<br>(248 / 63.5) | 247 / 63.2<br>(249 / 63.8) |
| | All (log-uniform) | 68.2 / 8.8<br>(68.2 / 8.8) | 151 / 38.4<br>(152 / 38.4) | 151 / 38.4<br>(152 / 38.3) | 151 / 38.3<br>(152 / 38.4) |
| `mathri_gdf_p0_x8` | [-π/2, π/2] | 239 / 21.8<br>(239 / 21.7) | 338 / 40.8<br>(337 / 40.8) | 338 / 40.9<br>(336 / 40.9) | 338 / 40.8<br>(337 / 40.7) |
| | All (log-uniform) | 134 / 10.4<br>(134 / 10.4) | 224 / 26.4<br>(223 / 26.5) | 223 / 26.4<br>(224 / 26.5) | 224 / 26.5<br>(224 / 26.5) |
| `mathri_gdf_p0_x16` | [-π/2, π/2] | 349 / 19.7<br>(346 / 19.5) | 467 / 28.7<br>(462 / 28.4) | 466 / 28.7<br>(463 / 28.4) | 467 / 28.6<br>(462 / 28.4) |
| | All (log-uniform) | 227 / 11.9<br>(227 / 11.9) | 334 / 20.1<br>(331 / 19.8) | 334 / 19.9<br>(331 / 19.8) | 334 / 19.9<br>(331 / 19.9) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_gdf_p0` | faithful (within an ulp), in round-to-nearest (in every mode, see below) | no axiom |
| `mathri_gdf_pN` | run `mathri_gdf_p0` | |

`±0` gives `±0`, `±∞` gives `±π/2` rounded to nearest, NaN gives NaN. The program runs its kernels on FMAs; the FMA-free ladder has the same program on the FMA-free kernels. There is no `_cr` (no search of the hardest cases has been run), no `_in` and no binary64 function yet.

## The program

On `a = |x|`, in binary64, rounded once to binary32 with the sign of `x` (`Mathri/Special/Gd/F32/P0/Fn.lean`):

    a ≤ 2^-12      a                                     gd a = a - a³/6 + …
    a < 32         s = sinh a                            the kernel of sinhf, relatively accurate for every a
                   s ≤ 1: atan s;  s > 1: π/2 - atan(1/s)     the core of atanf
    otherwise      π/2

The kernel is within `2^-25·gd a` of `gd a` (`Mathri.Special.Gd.gdK_spec`). `gd` could be taken from `2·arctan(tanh(x/2))` too, but that needs a second division for `tanh`. The shell (`Mathri/Special/Gd/F32/P0/Shell.lean`) also serves [`logcoshf`](logcosh.md) and [`invgdf`](invgd.md).

Outside round-to-nearest `mathri_gdf_p0` runs `mathri_gdf_p0_any` (`Mathri/Special/Gd/F32/P0/Any.lean`), without a change of the mode: the same kernel in binary64 in the caller's mode, without FMA, rounded to binary32 on its words, within an ulp in every mode with no axiom (`Mathri.Special.Gd.F32.P0.Any.anyFn_spec`).

## Tests

`tests/ext_gd.c` compares the function with MPFR (`tools/check_ext.py`).
