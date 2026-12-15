# Sparse prime surgery in completely multiplicative sequences

A Lean 4 project for Brice Pouly's [paper on normality, rare-event realization and optimal repair](https://doi.org/10.5281/zenodo.22959140). **Partial formalization.** The [Palomar manifest](formalization.yaml) is a draft for a single record. No submission or registry decision has been made.

## What the proofs give

- [Stability](SparseSurgery/Stability.lean) under any change of finite reciprocal prime mass, including changes chosen after seeing the base.
- [Long words](SparseSurgery/Stability.lean) in an arbitrarily small ball, with a prescribed prefix. The length exceeds every fixed multiple of the scale in Theorem 2.4.
- [Several cells](SparseSurgery/Triangular.lean) can be placed in forward order and repaired in reverse order. The argument needs at most one reserved prime per earlier position.
- [Shorter windows](SparseSurgery/Critical.lean) allow the equality **α = √(σ/2)** in Theorem 2.6, with a further gain in the deficit and a larger quota at every origin. The [actual count law](SparseSurgery/Poisson.lean) has total variation distance tending to one from Poisson(1), with mean tending to infinity.
- [Relative category](SparseSurgery/Baire.lean), [finite compression](SparseSurgery/Compression.lean) and [predictable flips](SparseSurgery/Predictable.lean) have separate proofs.

[Longer words and shorter windows](docs/longer-blocks.pdf) gives the argument in eight pages with links to [the proof revision](https://github.com/Vulkin-prog/sparse-prime-surgery-lean/tree/eb6af7d32783d83dc143730bbafc027b7b2b9806). The [TeX source](docs/longer-blocks.tex) is included.

The [research log](docs/findings.md) identifies the changes, conventions and remaining obstacles. The [31 source statements](docs/concordance.md) and [source digests](docs/source.json) fix the edition.

## Reproduction

Use [Lean v4.37.0-rc2](lean-toolchain) with the [locked dependencies](lake-manifest.json).

```sh
lake exe cache get
lake build
python3 scripts/axioms.py
lake comparator --paranoid --json
python3 scripts/check_sources.py
```

The comparator requires its Linux sandbox and verifier dependencies. [Challenge](Challenge.lean) declares 112 independent targets with the Palomar placeholder convention. [Solution](Solution.lean) supplies proofs without importing Challenge. The [axiom inventory](docs/axioms.json) covers 369 declarations. See the [local comparison](docs/comparator-report.json), [rendering check](docs/rendering.json) and [validation hashes](docs/validation.json).

## Credits

Brice Pouly wrote the mathematical source. OpenAI Codex (GPT-6) prepared this Lean development and the accompanying research notes at his request. Software is [Apache-2.0](LICENSE). The mathematical text and adaptations retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [notice](NOTICE) and [reuse record](docs/reuse.json).
