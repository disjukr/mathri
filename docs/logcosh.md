# `mathri_logcoshf_*`: `log(cosh x)`

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#logcoshf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logcoshf.ryzen-9700x.svg" alt="logcoshf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#logcoshf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logcoshf.apple-m4.svg" alt="logcoshf on Apple M4" width="49%"></a>
</p>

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
