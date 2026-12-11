# Trapping solutions between upper and lower solutions on a time scale

John M. Davis · December 10, 2026

[Read the note (PDF)](paper/upper-lower-solutions.pdf) · [LaTeX source](paper/upper-lower-solutions.tex) · [Lean audit](audit.txt)

The main declaration is `TimeScale.Inequalities.Green650.Window.theorem654`.
It uses the AFTS lower- and upper-solution predicates, ordering on the closed
solution interval, bracketing of the two boundary values, and joint continuity
of the forcing on the equation strip. The window has a and b in the ambient
scale, a ≤ b, and a < σ²(b).

The conclusion supplies an AFTS ambient solution with its two derivative
witnesses and proves the prescribed pointwise bounds on [a, σ²(b)] ∩ T.

* `ShiftedMaximum.lean` proves a shifted maximum principle. On a positive
  excursion, the fundamental theorem gives a positive velocity somewhere
  on the rising part and a negative one somewhere on the falling part.
  Nonnegative shifted acceleration forces the opposite order on these velocities.
* `TwoTimeGreen.lean` takes a continuous, uniformly bounded assignment
  from a candidate trace to a continuous forcing on pairs (s,r). Integration
  on the forward-jump graph evaluates r = σ(s). It proves existence of a
  fixed point and constructs its twice-integrated ambient representative.
* `UpperLower654.lean` clamps the state between the barriers at r and clips
  the signed violation to [-1,1]. It applies the maximum principle to both
  differences and recovers the original equation on the entire equation interval.

Build with Lean 4.36.0 from the repository root.

```sh
lake update
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

The Lake configuration pins AFTS to `28a1f47482f58a00d91088b7914eacc8bb51e6c1`.
The included 6.50 modules provide the Green kernel, integration on the jump
graph, and compact-image Schauder. The five finite-dimensional Brouwer
dependency modules are from [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c);
their MIT license is included in `FixedPointTheorems/`.

PrintedForcing654.lean checks the printed forcing on the mixed scale. The revised note and standalone LaTeX source are in paper/. The combined declaration audit is in audit.txt.

## License

The code is released under the Apache 2.0 license (see `LICENSE`), except the files in
`FixedPointTheorems/`, which keep their MIT license. The note in `paper/` is released under
CC BY 4.0.
