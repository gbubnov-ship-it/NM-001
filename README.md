# NM-001 · Motzkin meanders for generalized Nicomachean identities

**Gregory Bubnov · Chaos Control Laboratories, Prague · 29 December 2026**

[Preprint (PDF)](NM-001-Preprint-v1.0.pdf) · [Zenodo DOI 10.5281/zenodo.25744148](https://doi.org/10.5281/zenodo.25744148) · [Lean proof](NM001.lean) · [Numerical checks](check.py)

For integers p > q ≥ 2 with p odd, consider finite real lists such that every prefix has a nonnegative sum S and its sum of pth powers equals S raised to q. We construct a length-preserving bijection with Motzkin walks that start at zero, stay nonnegative and may end at any height. Changing the exponents changes the levels. The count depends only on the list length.

## Formal results

- `NM001.motzkinEquiv` constructs the equivalence.
- `NM001.universality` asserts its existence for every finite length.
- `NM001.exact_count` identifies the solution type with a finite type of the size given by the first-step recurrence.

The closed binomial formula, infinite-sequence observation and changes of sign and parity assumptions are discussed in the paper. These extensions are outside the Lean development. The note cites prior work and makes no claim to historical priority.

## Reproduce the checks

Install Lean via elan. The project pins Lean and Mathlib to v4.19.0. In this directory run

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true NM001.lean
python3 check.py
```

The first two commands need network access. The Python script uses only the standard library, requires Python 3.10 or later and should be run with assertions enabled. See [Lean output](lean-check.txt) and [test results](tests.txt). The proof was checked with the Lean 4.19.0 compiler and matching Mathlib compiled modules. The three reported axioms are propext, Classical.choice and Quot.sound.

## Citation and research process

Bubnov, Gregory (2026). *Motzkin meanders for generalized Nicomachean identities*. NM-001, version 1.0. Zenodo. https://doi.org/10.5281/zenodo.25744148

Gregory Bubnov initiated and directed the investigation. ChatGPT assisted with mathematical development, writing, formalization and numerical testing. Other AI models provided critical feedback. This is a preprint without independent human peer review.

## Licenses

The [MIT license](LICENSE) covers the code. The preprint and explanatory text are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
