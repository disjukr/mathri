# `mathri_invgdf_*`: the inverse Gudermannian function

`gd⁻¹ x = arsinh(tan x)` for `|x| < π/2` (`Mathri.Special.Invgd.invgd`), the inverse of [`gd`](gd.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#invgdf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/invgdf.ryzen-9700x.svg" alt="invgdf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#invgdf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/invgdf.apple-m4.svg" alt="invgdf on Apple M4" width="49%"></a>
</p>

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
