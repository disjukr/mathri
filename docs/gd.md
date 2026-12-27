# `mathri_gdf_*`: the Gudermannian function

`gd x = arctan(sinh x) = 2·arctan(tanh(x/2))` (`Mathri.Special.Gd.gd`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_gdf_p0` | [-π/2, π/2] | 129 / 54.7<br>(129 / 54.9) | 212 / 213<br>(212 / 213) | 212 / 213<br>(212 / 213) | 212 / 213<br>(212 / 213) |
| | All (log-uniform) | 34.0 / 19.4<br>(34.0 / 19.3) | 118 / 119<br>(118 / 120) | 118 / 119<br>(118 / 119) | 118 / 120<br>(118 / 120) |
| `mathri_gdf_p0_x4` | [-π/2, π/2] | 164 / 25.4<br>(163 / 25.4) | 250 / 63.8<br>(251 / 63.7) | 251 / 63.8<br>(251 / 63.8) | 250 / 63.9<br>(251 / 63.8) |
| | All (log-uniform) | 69.2 / 9.0<br>(69.3 / 8.9) | 148 / 37.6<br>(148 / 37.6) | 148 / 37.6<br>(148 / 37.6) | 148 / 37.8<br>(148 / 37.5) |
| `mathri_gdf_p0_x8` | [-π/2, π/2] | 237 / 22.3<br>(236 / 22.3) | 336 / 40.4<br>(337 / 40.6) | 336 / 40.5<br>(336 / 40.7) | 336 / 40.4<br>(336 / 40.8) |
| | All (log-uniform) | 133 / 10.3<br>(133 / 10.4) | 223 / 26.4<br>(223 / 26.6) | 223 / 26.2<br>(223 / 26.6) | 223 / 26.2<br>(224 / 26.6) |
| `mathri_gdf_p0_x16` | [-π/2, π/2] | 359 / 20.6<br>(360 / 20.6) | 474 / 29.2<br>(474 / 29.1) | 474 / 29.1<br>(474 / 29.0) | 474 / 29.1<br>(472 / 29.2) |
| | All (log-uniform) | 229 / 12.2<br>(228 / 12.1) | 331 / 20.1<br>(332 / 20.1) | 331 / 20.2<br>(331 / 20.2) | 331 / 20.1<br>(331 / 20.1) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_gdf_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_gdf_pN` | run `mathri_gdf_p0` | |

`±0` gives `±0`, `±∞` gives `±π/2` rounded to nearest, NaN gives NaN. The program has no FMA: the same code serves both ladders. There is no `_cr` (no search of the hardest cases has been run), no `_in` and no binary64 function yet.

## The program

On `a = |x|`, in binary64, rounded once to binary32 with the sign of `x` (`Mathri/Special/Gd/F32/P0/Fn.lean`):

    a ≤ 2^-12      a                                     gd a = a - a³/6 + …
    a < 32         s = sinh a                            the kernel of sinhf, relatively accurate for every a
                   s ≤ 1: atan s;  s > 1: π/2 - atan(1/s)     the core of atanf
    otherwise      π/2

The kernel is within `2^-25·gd a` of `gd a` (`Mathri.Special.Gd.gdK_spec`). `gd` could be taken from `2·arctan(tanh(x/2))` too, but that needs a second division for `tanh`. The shell (`Mathri/Special/Gd/F32/P0/Shell.lean`) also serves [`logcoshf`](logcosh.md) and [`invgdf`](invgd.md).

## Tests

`tests/ext_gd.c` compares the function with MPFR (`tools/check_ext.py`).
