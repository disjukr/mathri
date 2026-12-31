# `mathri_gdf_*`: the Gudermannian function

`gd x = arctan(sinh x) = 2·arctan(tanh(x/2))` (`Mathri.Special.Gd.gd`).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#gdf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/gdf.ryzen-9700x.svg" alt="gdf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#gdf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/gdf.apple-m4.svg" alt="gdf on Apple M4" width="49%"></a>
</p>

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
