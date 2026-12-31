# `mathri_invgd_*`: the inverse Gudermannian function in binary64

`invgd x = asinh(tan x)` for `|x| < π/2` (`Mathri.Special.Invgd.invgd`), the integral of `sec` from `0` and the
inverse of `gd`: the function of the binary32 `mathri_invgdf_*` ([invgd.md](invgd.md)). It is odd, `0` at `0` and
grows to the poles at `±π/2`; no binary64 is `±π/2`, and the largest result is below `39`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_invgd_p0` | (-π/2, π/2) | 104 / 33.3<br>(135 / 50.7) | 190 / 194<br>(214 / 215) | 190 / 194<br>(214 / 215) | 188 / 195<br>(214 / 215) |
| | All (log-uniform) | 104 / 33.7<br>(134 / 50.7) | 191 / 194<br>(214 / 215) | 190 / 194<br>(214 / 215) | 189 / 195<br>(214 / 215) |
| `mathri_invgd_p0_x2` | (-π/2, π/2) | 114 / 22.1<br>(135 / 33.7) | 200 / 101<br>(221 / 111) | 200 / 101<br>(221 / 111) | 200 / 101<br>(221 / 111) |
| | All (log-uniform) | 114 / 22.2<br>(135 / 33.8) | 200 / 101<br>(221 / 111) | 200 / 101<br>(221 / 111) | 200 / 101<br>(221 / 111) |
| `mathri_invgd_p0_x4` | (-π/2, π/2) | 151 / 21.9<br>(181 / 31.1) | 238 / 58.5<br>(267 / 63.9) | 238 / 58.5<br>(267 / 64.0) | 239 / 58.4<br>(268 / 64.0) |
| | All (log-uniform) | 151 / 21.9<br>(181 / 31.1) | 239 / 58.5<br>(268 / 64.1) | 239 / 58.5<br>(268 / 64.2) | 239 / 58.3<br>(268 / 64.0) |
| `mathri_invgd_p0_x8` | (-π/2, π/2) | 185 / 18.8<br>(248 / 28.2) | 306 / 36.6<br>(385 / 46.4) | 306 / 36.7<br>(385 / 46.3) | 306 / 36.7<br>(385 / 46.3) |
| | All (log-uniform) | 186 / 19.0<br>(248 / 27.9) | 307 / 36.8<br>(386 / 46.5) | 307 / 36.8<br>(386 / 46.4) | 307 / 36.8<br>(387 / 46.4) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_invgd_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_invgd_pN` | run `mathri_invgd_p0` | |

`±0` give `±0`; every other input with `|x| ≥ π/2`, the infinities included, and NaN give NaN. There is no `_cr`
(no search of the hardest cases has been run), no `_in` and nothing outside round-to-nearest.

## The program

(`Mathri/Special/Invgd/F64/Fn.lean`) One quadrant, `a = |x|`, with no reduction and no `sin`:

    a < 0.79        a + (a·z)·P(z), z = a²             P of degree 15
    a < π/2         -log(tan((π/2 - a)/2))
    otherwise       NaN

In the second line `vh + vl = π/2 - a` is exact: `π/2 = pi2h + pi2l`, and `pi2h - a` is exact. Then
`tan(vh/2) = (vh/2)·(1 + h) = m + ml`, with `h = vh²·H(vh²)` and `H` of degree 9, and the result is
`-K(m, c)`, `K` the kernel of the logarithm with an addend and `c = (ml + (vl/2)·(1 + m²))/m`. Both arms are
computed and one is selected, then the sign of `x` is applied. The FMA and FMA-free programs differ in the kernel
of the logarithm and in the steps of Estrin's schemes for `P` and `H`, which the FMA program fuses
(`Mathri.Special.Invgd.F64.maF`; the lemma `near_ma` bounds both).

## The proof

* The polynomials (`Mathri/Special/Invgd/F64/Poly.lean`): the derivative of `asinh(tan a) - a - a³·P(a²)` is
  `1/cos a - Q(a²) = (1 - Q(a²)·cos a)/cos a`, and Chebyshev certificates bound the polynomials next to
  `1 - Q·cos` and `(1 + w·H(w))·cos(u/2) - sin(u/2)/(u/2)`, `w = u²`. `tools/gen_invgd.py` writes `P`, `H` and
  the certificates.
* Below `0.79` (`Small.lean`, `small_spec`): the term added to `a` is within `0.45·2^-53` of `a³·P(a²)`, which
  is half an ulp of the result from `1/2` on; below `1/2` the errors are relative to `a`.
* From `0.79` on (`H.lean`, `Addend.lean`, `Tan.lean`, `Arg.lean`; `big_spec` in `Core.lean`): `log m + c` is `log(tan((π/2 - a)/2))` within `0.43·2^-54`, or within `3·2^-54`
  when `π/2 - a` is below `2^-20`, where the result is above `13`.

## Tests

`tests/ext_invgd64.c` compares the function and its SPMD versions with MPFR (`tools/check_ext.py`), the doubles on
both sides of `±π/2` included.
