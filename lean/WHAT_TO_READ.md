# Reading the rank-two differential-operator Hochschild trace theorem

[CobarTrace.rank_two_hochschild_trace_growth](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) extends the algebraic calculation in Lemma 6.3(2) of [*Reversible Finsler Metrics Guarantee Infinitely Many Closed Geodesics on Projective Spaces and Exotic Spheres*](https://doi.org/10.5281/zenodo.25177380). See the [public v1.02 source](https://github.com/david44hello/paper_reversible-finsler-geodesics/blob/v1.02/tex/goel_reversible_finsler_v1.02.tex), lines 933–959.

## Setting and graded minimal cobar algebra

Fix any integer `q ≥ 2` and any scalar `lam ∈ 𝔽₂`. Let `CobarAlg = FreeAlgebra (ZMod 2) (Fin 3)` denote the free associative `𝔽₂`-algebra `𝔽₂⟨a, z, t⟩` graded by `|a| = 1`, `|z| = q - 1`, and `|t| = q + 1`. Let `degSubmodule q n` be its degree-`n` homogeneous subspace, let `azDegSubmodule q n` be the degree-`n` homogeneous subspace of the `{a, z}`-subalgebra, and for the differential `d : CobarAlg →ₗ[ZMod 2] CobarAlg` below, let

```text
hochschildB0 d = im(d) + span_𝔽₂([CobarAlg, CobarAlg])
```

be the subspace of internal boundaries and commutators (the bar-length-zero projection of total Hochschild boundaries; note that a commutator such as `[t, a]` belongs to `hochschildB0 d` even though it is not a `d`-cycle, so linear independence of `d`-cycles modulo `hochschildB0 d` suffices for the paper's Hochschild trace test).

## Structure of the theorem

The single compared theorem proves four coupled parts:

1. **Graded minimal cobar DGA differential (all `q ≥ 2`, both `lam ∈ 𝔽₂`).** Via a dual-numbers lift `CobarAlg →ₐ[ZMod 2] DualAlg CobarAlg`, there exists a unique `𝔽₂`-linear derivation `d` on `CobarAlg` satisfying `d a = 0`, `d z = 0`, and `d t = [a, z] + lam • a^q`. In characteristic two `d ∘ d` is again a derivation vanishing on all three generators, so `d ∘ d = 0` identically on `CobarAlg`; furthermore `d` vanishes on `degSubmodule q 0` and maps `degSubmodule q (n + 1)` into `degSubmodule q n`.
2. **Commutative-projection obstruction (`lam = 1`).** For any commutative `𝔽₂`-algebra `R` and any `𝔽₂`-algebra homomorphism `φ : CobarAlg →ₐ[ZMod 2] R` killing `im d`, commutativity kills `[a, z]` and forces `φ a ^ q = 0`. Whenever `R` is reduced, `φ a = 0`, so every word in `azDegSubmodule q n` containing `a` maps to `0` and any pure-`z` word maps to `(φ z) ^ (n / (q - 1))`; hence `φ` collapses the entire degree-`n` `{a, z}`-subspace into the at-most-one-dimensional subspace `span {(φ z) ^ (n / (q - 1))}` in every degree `n`.
3. **Noncommutative rank-two differential-operator Hochschild trace (`lam = 1`, all `q ≥ 2`).** Over `B = 𝔽₂[x², y]` (`BasePoly = MvPolynomial (Fin 2) (ZMod 2)` with `X 0 = x²` and `X 1 = y`), the explicit `2 × 2` matrix representation `rankTwoRep q` modeling `a ↦ x`, `z ↦ y + x^q (d/dx)` on the free `B`-basis `{1, x}` (using `x^q = (x²)^(q/2) · x` for odd `q` and `(x²)^(q/2) · 1` for even `q`), and `t ↦ 0` satisfies `[matA, matZ q] + matA^q = 0` in characteristic two for every `q ≥ 2`, hence annihilates `im d` identically on `CobarAlg`. Its `2 × 2` matrix trace `rankTwoTrace q` therefore vanishes on all of `hochschildB0 d`. For every odd `j ≥ 1` and every `i ≥ 0` with `i + q` odd, `rankTwoTrace q (a^i z^j)` has exact `y`-degree `j - 1` and coefficient `1` at `(x²)^((i + q - 1) / 2) y^(j - 1)` (by binomial expansion for odd `q`, and as a single exact monomial for even `q`).
4. **Unbounded linear lower bounds in `CobarAlg ⧸ hochschildB0 d` (all `q ≥ 2`, both `lam ∈ 𝔽₂`).** For every integer `m ≥ 1`, let `N := ⌊2m / (q - 1)⌋ + 1` (integer division). The `⌊N / 2⌋` odd indices `1 ≤ j ≤ ⌊2m / (q - 1)⌋` (empty when `2m < q - 1`) give `d`-cycles `a^(2m - (q - 1) j) z^j ∈ azDegSubmodule q (2m)` with `i + q` automatically odd across all `q ≥ 2`, whose classes in `CobarAlg ⧸ hochschildB0 d` are linearly independent over `𝔽₂` (detected by pairwise distinct `y`-degrees under `rankTwoTrace q` when `lam = 1`, and by the polynomial map `a ↦ X 0, z ↦ X 1, t ↦ 0` when `lam = 0`, which establishes linear independence for all `N` indices `0 ≤ j ≤ ⌊2m / (q - 1)⌋`). Moreover, `⌊N / 2⌋` is unbounded as `m → ∞`.

## Scope boundary and supporting library

The higher-bar-length Hochschild chain complex, Adams' cobar quasi-isomorphism to chains on based loops, the identification `HH_*(A, ∂) ≅ H_*(Λ M; 𝔽₂)` with free-loop homology, Finsler Morse theory, polygon-collar doubling, odd-degree loop transfer, Cohen–Jones–Yan spectral sequences, and the manifold closed-geodesic theorems (Theorems 1–2) remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the compared theorem plus 17 separate supporting declarations in `ReversibleFinsler`: 12 supporting theorems (`t01`–`t12`, including global quadratic convexity, finite-partition arclength/reparametrization bounds, `K = C₂ × C₂` polygon momentum matching, damped series with positive weights on nonpositive terms and collar rescaling, Fekete index iteration and complex root-kernel periodicity, `UD`/`SR` filtration passage and maximal-interval dyadic halving, `HP²`/`OP²` suspension–Hopf congruences, finite-cover descent, bar-length-0 quotient descent, `q ∈ {3, 4}` rank-two trace, dim-7 cobar support arithmetic and five char-2 squarings in supplied `Dim7CJYData` pages, and dim 2–7 profile classification plus conditional Theorem 1/2/4.9 routing) and 5 abstract non-vacuity consistency witnesses. The compared [proof](RegistrySolution.lean) imports only Mathlib and does not import `ReversibleFinsler`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning and is excluded from proof replay; the solution and supporting library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 16 proof modules (`ReversibleFinsler`, its 14 submodules, and `RegistrySolution`). All 992 requested safe names (991 distinct safe names, with `Matrix.diag.eq_1` listed twice, and 552 private) were covered with 0 missing. One compiler-generated partial recursion helper (`CobarTrace.evalWord._unsafe_rec`) was skipped; its safe mathematical parent definition (`CobarTrace.evalWord`) is included in the export.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (50,256 declarations), `con-leche` (50,259 declarations), `con-ron` (50,259 declarations), and bundled NanoDa (52,309 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `ReversibleFinsler_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `6d79d86e0fcb10d7e49581c9ee3a207f768c9eca2d455001d5be78c1fc648a57` (50,259 declaration records, 343,397,493 bytes). Both versions of NanoDa reported 52,309 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
