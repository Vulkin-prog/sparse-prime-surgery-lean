# Source concordance

Brice Pouly, [Sparse prime surgery in completely multiplicative sequences: Normality, rare-event realization and optimal repair](https://doi.org/10.5281/zenodo.22959140). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 31 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `sparse_prime_surgery_en.pdf`


### `prime_surgery_publication/source/prime_surgery.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 2.1 | 5 | 112–114 | `Known stability of normality` |
| Lemma 2.2 | 6 | 141–156 | `lem:rankin` |
| Lemma 2.3 | 6 | 169–171 | `Private pivots at the endpoint` |
| Theorem 2.4 | 6 | 185–187 | `Prescribed long words from every base` |
| Lemma 2.5 | 7 | 203–209 | `Private pivots across many blocks` |
| Theorem 2.6 | 7 | 214–226 | `Distributed excess intensity` |
| Proposition 2.7 | 8 | 244–246 | `Relative Baire statements` |
| Lemma 3.1 | 9 | 292–298 | `Consequences of rank` |
| Proposition 4.1 | 11 | 384–392 | `Reservoir geometry` |
| Lemma 4.2 | 12 | 428–436 | `Deterministic two-guard control` |
| Lemma 4.3 | 13 | 462–472 | `Weighted search` |
| Proposition 4.4 | 14 | 477–479 | `All finite marks are available` |
| Theorem 5.1 | 15 | 510–517 | `Marked realization` |
| Lemma 5.2 | 15 | 521–523 | `Periodic approximation with intensity` |
| Corollary 5.3 | 16 | 557–564 | `Finite count vectors and first moments` |
| Proposition 5.4 | 17 | 574–576 | `Compatibility and universality in a class` |
| Proposition 5.5 | 17 | 588–605 | `Moment-preserving realization` |
| Theorem 6.1 | 19 | 651–662 | `Finite projections and finite dependence` |
| Corollary 6.2 | 22 | 740–742 | `Arithmetic realization of finite indistinguishability` |
| Theorem 7.1 | 22 | 762–777 | `Optimal cardinality` |
| Lemma 7.2 | 23 | 784–792 | `Column compression` |
| Corollary 7.3 | 24 | 845–855 | `Robustness and deterministic motifs` |
| Theorem 8.1 | 25 | 868–891 | `Lattice law and comparison on the same base` |
| Lemma 8.2 | 26 | 903–909 | `Overlap control` |
| Lemma 8.3 | 26 | 933–935 | `Left anchoring` |
| Lemma 8.4 | 27 | 957–968 | `Collective-column cost` |
| Theorem 9.1 | 28 | 998–1009 | `A fixed output at optimal first-order cost` |
| Theorem 9.2 | 29 | 1022–1040 | `Arbitrarily slow support growth with one new prime` |
| Proposition 10.1 | 30 | 1059–1066 | `Predictable flips preserve the product law` |
| Proposition A.1 | 31 | 1106–1113 | `Distributed insertion with all positive weights summable` |
| Proposition A.2 | 31 | 1123–1131 | `Reversible single-threshold realization with all positive weights summable` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
