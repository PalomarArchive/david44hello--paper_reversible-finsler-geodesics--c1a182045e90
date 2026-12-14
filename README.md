# Rank-two differential-operator Hochschild trace and minimal cobar linear lower bounds over `𝔽₂`

For a minimal noncommutative cobar algebra `CobarAlg = 𝔽₂⟨a, z, t⟩` with `|a| = 1`, `|z| = q - 1`, `|t| = q + 1`, and differential `d a = 0`, `d z = 0`, `d t = [a, z] + lam • a^q`, every commutative reduced algebra projection killing `im d` collapses the `{a, z}`-subalgebra to dimension at most `1` per degree when `lam = 1`. Lean proves that a noncommutative `2 × 2` differential-operator Hochschild trace over `𝔽₂[x², y]` overcomes this obstruction to establish unbounded linear lower bounds modulo internal boundaries and commutators for `lam = 1`, while the polynomial projection establishes the full cycle family for `lam = 0`, across every `q ≥ 2`, extending the algebraic calculation in [Lemma 6.3(2)](https://doi.org/10.5281/zenodo.25177380).

| Parameter | Verified result |
|---|---|
| All `q ≥ 2`, `lam ∈ 𝔽₂` | Existence, uniqueness among derivations, degree-`-1` homogeneity, and `d ∘ d = 0` for the differential `d` with `d a = 0`, `d z = 0`, `d t = [a, z] + lam • a^q`. |
| `lam = 1` (obstruction) | Every commutative `𝔽₂`-algebra map `φ` killing `im d` satisfies `φ a ^ q = 0`; when `R` is reduced, `φ a = 0` and `φ(azDegSubmodule q n)` has dimension at most `1` in every degree `n`. |
| `lam = 1` (rank-two trace) | The `2 × 2` representation `rankTwoRep q` (`a ↦ x`, `z ↦ y + x^q (d/dx)`, `t ↦ 0`) kills `im d` identically; its trace `rankTwoTrace q` vanishes on `hochschildB0 d = im d ⊔ span [A, A]` (internal boundaries and commutators, i.e., the bar-length-zero projection of total Hochschild boundaries) and has exact leading `y`-degree `j - 1` on `a^i z^j` for odd `j` and odd `i + q`. |
| All `q ≥ 2`, `lam ∈ 𝔽₂`, `m ≥ 1` | Letting `N := ⌊2m / (q - 1)⌋ + 1`, the `⌊N / 2⌋` odd-`j` cycle words `a^(2m - (q - 1) j) z^j` (empty when `2m < q - 1`; full `N`-word family at `lam = 0`) are linearly independent over `𝔽₂` in `CobarAlg ⧸ hochschildB0 d`, growing without bound as `m → ∞`. |

[Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

The sole comparison covers `CobarTrace.rank_two_hochschild_trace_growth`. The higher-bar-length Hochschild complex, Adams' cobar quasi-isomorphism to chains on based loops, the identification of Hochschild homology with free-loop homology, Finsler Morse theory, polygon-collar doubling, odd-degree loop transfer, Cohen–Jones–Yan spectral sequences, and the manifold closed-geodesic theorems remain outside it. The [supporting library](lean/CLAIM_MAP.tsv) contains 17 separate declarations (12 supporting theorems and 5 abstract non-vacuity consistency witnesses).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
