# Research log

## Scope

The [release](https://doi.org/10.5281/zenodo.22959140) has [31 indexed statements](concordance.md). Page and line references in that index apply to the archived edition. The new results below concern the deterministic branch and two auxiliary parts of the probability argument. These changes have not been merged into the article. The independent development uses no asserted distributional estimates about random multiplicative functions.

For positive integers we use integer signs with the ordinary product rule. A value zero is adjoined at the unused argument zero. We index ordinary averages by the range from 0 to N−1 and evaluate at 1+n+a. The sign at every prime can be changed independently. A finite set of changes acts through the parities of the corresponding valuations. The [definitions](../SparseSurgery/BasisData.lean) are repeated in the independent statement file.

## Coverage and changes to the statements

| Source | Entry points in `SparseSurgery` | Result and qualification |
|---|---|---|
| Theorem 2.1 | `approximate_words`, `periodic`, `stability` | Equivalence for normality defined by the ordinary averages of all nonempty squarefree products of shifts. The choice of signs can depend on the whole base. The stability principle is already in the literature as acknowledged in the article. |
| Lemma 2.2 | `rankin`, `euler_log`, `all_cutoffs`, `fixed_d` | The Rankin inequality includes η = 1/2. The logarithmic Euler estimate has absolute constant 38. At a fixed dilation d the former little-o term can be replaced by an explicit saving of u in the exponent, eventually for every d > 0. |
| Lemma 2.3 | `many_starts`, `more_pivots`, `original_pivots`, `private_site` | More than N/4 usable starts in the first half of the interval, including the source ceiling/floor convention. For m > 0 the required cutoff exceeds m, so a pivot cannot divide a second position. |
| Theorem 2.4 | `repair`, `reach`, `long_words`, `prescribed` | Arbitrary words, prefixes and successive lower bounds. A cofinal set of eligible scales suffices. The original statement is also given with dyadic witnesses. |
| Lemma 2.5 | `place`, `triangular`, `distributed` | Insert any words in K cells using at most Km changes above Y. The sufficient loss is mA(2N,Y)+m(K−1)m(D/Y+1) with the subtraction truncated at zero. Allow m ≤ D and drop disjointness under the loss test. |
| Theorem 2.6 | `cover`, `constant_power`, `excess`, `shorter`, `divergence` | Include equality at √(σ/2) and a further increase of the deficit for fixed 0 < σ ≤ 1. Both the total variation and mean assertions refer to actual counts. |
| Proposition 2.7 | `cap_exact`, `complete`, `separable`, `family_normal`, `residual_words`, `residual_excess` | Sequential completeness, a countable dense set, stability and explicit intersections of open dense sets. The topology uses inequalities for balls in the component, expressed without a global finite metric on all sign functions. Each recurrence assertion fixes its data in advance. |
| Lemma 7.2 | `compression`, `actions_count` | Deterministic part. The code uses at most b singletons and π(b) small-prime labels. The arithmetic union estimate with the one-window input remains open here. |
| Lemma 8.4 | `heavy`, `volume_ratio` | Both mask-count and ratio inequalities. The first counts distinct transformations, even when many prime sets induce the same mask. |
| Proposition 10.1 | `triangular_bits`, `stays_fair`, `same_product`, `predictable` | A measurable family of bit flips indexed by an auxiliary seed and the strict input past preserves the complete measure on infinite prime-sign sequences. Uniform prefixes independent of every seed event remain so. Boolean addition represents sign multiplication. |
| Proposition A.1 | `all_powers`, `fits_small`, `appendix` | Replace the power 1/3 by any fixed d ≤ 1/2, use the larger quota and allow arbitrary bases. One output has finite cost for every positive weight exponent. Only its reciprocal cost is required to be less than ε. |

## Quantitative gains

Write L = log N, J = log L, u = √(L/(2J)) and h = (J + (log J)/2 − 7)u. The new length is ⌊exp(h−u)⌋. Compared with exp(Ju), its unrounded ratio is exp(((log J)/2−8)u), which diverges. The finite lower bounds J ≥ 480000 and log J ≥ 16 used to certify the estimates are deliberately coarse. They are sufficient asymptotic conditions, with no practical cutoff claimed.

For c = √σ, every eventually nonnegative deficit a(L) ≤ ch−2u−4 works with a quota ⌊exp(u/8)⌋. At the former critical deficit cJu this buys at least another u in the exponent eventually, so the new windows can be smaller by an unbounded factor. The fixed-power construction does not make claims above the leading coefficient c. Nor does the all-power construction give that same fixed positive coefficient for all σ at once.

The triangular proof chooses at most one private pivot at each earlier site, avoiding precisely those primes in subsequent placement. It then repairs in reverse order. A later pivot can affect earlier words before those words are repaired. No symmetry between blocks is needed. The earlier bound with R₀ in Lemma 2.5 implies the new test. Indeed when m and K are positive, Y ≥ 2N would make every site defective and violate the old strict inequality. For 1 < Y < 2N we have R₀ ≥ Km. Empty requests are immediate.

## Checks on interpretation

- The origin x ranges from N through 2N+1−H inclusive. A start n must satisfy x+1 ≤ n ≤ x+H−ℓ. The compulsory guard is the one on the left. A last guard is supplied in the inserted word, though no right guard is imposed on an observed start.
- Each power budget is a bound on all finite partial sums of nonnegative charges. `cap_exact` proves its equivalence to summability with a bound on the full sum. This avoids reading Lean's value for a divergent infinite sum as a cost of zero.
- The Poisson lower bound tests the entire set of counts below the quota and therefore tends to one. Counting only the inserted witnesses would not identify the actual law. The output could contain additional starts and the estimates still hold.
- For predictable flips the finite prefix map depends on the original input past. Inversion is inductive. The proof does not justify a strategy using the current bit or the future. The finite-measure assumption in `predictable` includes the probability space in the source.
- The factorial estimate in `Mertens` was adapted from the author's [earlier project](reuse.json). Its definitions now live in `BasisData`. This branch needs neither smooth-number asymptotics nor a prime number theorem.

## Open obligations and proof order

1. **Random arithmetic.** Section 3 and the probabilistic continuation of Lemma 7.2 require a rank-to-cylinder interface for labelled sign patterns with one-window and two-window defects. The arithmetic input must be uniform for the growing lengths, pattern dictionaries and bounded-ratio domains used here. Matching a result about one fixed word does not supply that uniformity.
2. **Reversible control.** Proposition 4.1 through Theorem 5.1 and Proposition A.2 require a simultaneous control of every potential start, including the two guards, together with a weighted search. The triangular insertion proof permits unobserved starts and cannot guarantee extinction. The remaining parts of Section 5 also require the marked-process topology and first-moment control.
3. **Finite dependence.** Theorem 6.1 needs a stationary marked construction with exact specified projections, moment orders and a finite spatial dependence range. A collection of finite-dimensional marginal identities alone is insufficient. Corollary 6.2 also uses the marked realization.
4. **Optimal repair.** Theorems 7.1, 8.1 and 9.1–9.2, Corollary 7.3 and Lemmas 8.2–8.3 need the growing-radius random bounds, overlap estimates, anchoring and comparison on a single base. The two deterministic volume bounds do not show that the maxima coincide with high probability.

These are substantial separate developments. No counterexample to a numbered statement is being asserted. Revision, literature update, adversarial review and the joint submission decision remain pending until the coverage is complete.
