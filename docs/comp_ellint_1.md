# `mathri_comp_ellint_1f_*` and `mathri_comp_ellint_1_*`

`K(k) = ∫₀^{π/2} dθ/√(1 - k² sin²θ)`, the complete elliptic integral of the first kind of the modulus `k`
(`Mathri.Real.ellK`; C++'s `std::comp_ellint_1`): even, `π/2` at `0`, with a logarithmic pole at `±1`. `±1` give
`+∞`; `|k| > 1`, `±∞` and NaN give NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_comp_ellint_1f_p0` | within 1 ulp | `Mathri.Special.CompEllint1.F32.P0.Gen.certified` |
| `mathri_comp_ellint_1_p5` | within 32 ulp | `Mathri.Special.CompEllint1.F64.P5.Gen.certified` |

No axiom, no FMA: one program of each serves both ladders.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#comp_ellint_1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/comp_ellint_1.ryzen-9700x.svg" alt="comp_ellint_1 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#comp_ellint_1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/comp_ellint_1.apple-m4.svg" alt="comp_ellint_1 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#comp_ellint_1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/comp_ellint_1f.ryzen-9700x.svg" alt="comp_ellint_1f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#comp_ellint_1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/comp_ellint_1f.apple-m4.svg" alt="comp_ellint_1f on Apple M4" width="49%"></a>
</p>

## Gauss's theorem

Mathlib has the arithmetic-geometric mean but not its integral, so `Mathri/Special/Real/AgmIntegral.lean` proves

    ∫₀^{π/2} dθ/√(a²cos²θ + b²sin²θ) = π/(2·agm(a, b))        (gaussI_eq)

by Landen's substitution `tan(φ - θ) = (b/a)·tan θ`, in a form without a pole:

    φ = 2θ - arctan((a - b)·sin θ·cos θ/(a cos²θ + b sin²θ))

It carries `[0, π/2]` onto `[0, π]` and the integral of `(a, b)` to that of `((a + b)/2, √(ab))`
(`gaussI_step`). Along the iteration the integral is constant and lies between `π/2` over the larger and `π/2` over
the smaller of the two, which meet. With `(a, b) = (1, √(1 - k²))` that is `K(k)` (`ellK_eq`).

## The programs

`Mathri/Special/CompEllint1/F64/Fn.lean`:

    b = √((1 - k)(1 + k))                      within 4.01·2^-53, relative (comp_near)
    m = agm(1, b)                              7 steps and an arithmetic mean ([agm.md](agm.md)), 21·2^-53 (itK_ok)
    K = RN(π/2)/m                              24·2^-53 in all (kV_rel)

The factors `1 - k` and `1 + k` keep the relative accuracy near the poles, where `1 - k²` would lose it. The number of
steps is fixed for the worst `b`, `2^-26.5`. The binary32 program (`Mathri.IR.via64`) runs this one on the binary32
argument and rounds once.

Outside round-to-nearest, `_p5` runs its own program in the caller's mode, within 32 ulp with no axiom ([`AnyMode/NoFma.lean`](../Mathri/Special/CompEllint1/F64/AnyMode/NoFma.lean)).
