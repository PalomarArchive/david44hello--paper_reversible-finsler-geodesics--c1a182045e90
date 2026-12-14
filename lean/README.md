# Rank-two differential-operator Hochschild trace and minimal cobar linear lower bounds over `𝔽₂`

The [single compared theorem](RegistryChallenge.lean) extends the algebraic calculation in [Lemma 6.3(2)](https://doi.org/10.5281/zenodo.25177380) to every integer `q ≥ 2` and both `lam ∈ 𝔽₂` on `CobarAlg = 𝔽₂⟨a, z, t⟩` (`|a| = 1`, `|z| = q - 1`, `|t| = q + 1`). It proves existence, uniqueness among derivations, degree-`-1` homogeneity, and `d ∘ d = 0` for `d a = 0`, `d z = 0`, `d t = [a, z] + lam • a^q`; proves at `lam = 1` that every commutative projection killing `im d` forces `φ a ^ q = 0` and collapses `azDegSubmodule q n` to dimension at most `1` when `R` is reduced; proves at `lam = 1` that the `2 × 2` differential-operator representation `rankTwoRep q` kills `im d` and its trace vanishes on `hochschildB0 d = im d ⊔ span [A, A]` (internal boundaries and commutators, i.e., the bar-length-zero projection of total Hochschild boundaries) with exact leading `y`-degree `j - 1` on `a^i z^j` for odd `j` and odd `i + q`; and proves for every `m ≥ 1` linear independence modulo `hochschildB0 d` of `⌊(⌊2m / (q - 1)⌋ + 1) / 2⌋` odd-`j` cycle words (empty when `2m < q - 1`; all `⌊2m / (q - 1)⌋ + 1` words at `lam = 0`), yielding unbounded linear lower bounds.

The [proof](RegistrySolution.lean) imports only Mathlib. The [guide](WHAT_TO_READ.md) explains the algebraic construction and lists the [17 separate supporting declarations](CLAIM_MAP.tsv). The comparison excludes the higher-bar-length Hochschild complex, Adams' cobar quasi-isomorphism to chains on based loops, the identification with free-loop homology, Finsler Morse theory, and manifold closed-geodesic theorems.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and supporting library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 18 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
