module

public import SparseSurgery

/-! # Proofs of the advertised statements -/

open Finset Real Filter MeasureTheory Chebyshev
open scoped Classical Topology ENNReal
noncomputable section
namespace SparseSurgery
@[expose] public section

/-- Factorial estimate for the sum of log p divided by p. -/
theorem Results.log_prime_sum {X : ℝ} (hx : 1≤X) :
    (∑ p ∈ ⌊X⌋₊.primesLE, weight p) ≤ 2*log X :=
  SparseSurgery.log_prime_sum hx

/-- Half the squarefree product mass lies below the fourth power. -/
theorem Results.rad_bound {X : ℝ} (hx : 1<X) :
    ∏ p ∈ ⌊X⌋₊.primesLE, (1+1/(p:ℝ)) ≤ 2*(1+4*log X) :=
  SparseSurgery.rad_bound hx

/-- Abel summation with the unused Chebyshev allowance carried into the next step. -/
theorem Results.carry {η : ℝ} (he : 0 < η) (he' : η ≤ 1) (n : ℕ) :
    η*(∑ p ∈ n.primesLE,log p * (p:ℝ)^(η-1)) +
      η * (log 4*n - theta n)*((n:ℝ)+1)^(η-1) ≤
    log 4*(n:ℝ)^η :=
  SparseSurgery.carry he he' n

/-- A real cut-off is allowed. -/
theorem Results.shifted_chebyshev {η : ℝ} (he : 0 < η) (he' : η ≤ 1) {X : ℝ} (hx : 0 ≤ X) :
    η*(∑ p ∈ ⌊X⌋₊.primesLE, log p * (p:ℝ)^(η-1)) ≤ log 4 * X^η :=
  SparseSurgery.shifted_chebyshev he he' hx

/-- Uniform real Euler-product estimate for every positive tilt at most one. -/
theorem Results.euler_log {η X : ℝ} (he : 0 < η) (he' : η ≤ 1) (hx : 1<X) :
    log (∏ p ∈ ⌊X⌋₊.primesLE, (1+(p:ℝ)^(η-1))) ≤
      log (2*(1+4*log X))+38*exp (η*log X)/(η*log X) :=
  SparseSurgery.euler_log he he' hx

/-- The integer is the squarefree kernel times a square. -/
theorem Results.square_part  (n : ℕ) (hn : n ≠ 0) : n = rad (kernel n) * root n ^ 2 :=
  SparseSurgery.square_part n hn

/-- Cover defective sites by their squarefree parts and bounded roots. -/
theorem Results.root_cover  (x Y : ℝ) :
    bad x Y ⊆ ⌊Y⌋₊.primesLE.powerset.biUnion (fun F =>
      (Ioc (0:ℕ) ⌊√(x/(rad F:ℝ))⌋₊).image fun a => rad F * a^2) :=
  SparseSurgery.root_cover x Y

/-- The finite bound in Lemma 2.2, including the endpoint η = 1/2. -/
theorem Results.rankin {x η : ℝ} (hx : 0 ≤ x) (he : η ≤ 1/2) (Y : ℝ) :
    (#(bad x Y):ℝ) ≤ x^(1-η)*(∏ p ∈ ⌊Y⌋₊.primesLE, (1+(p:ℝ)^(η-1))) :=
  SparseSurgery.rankin hx he Y

/-- The elementary hypotheses on the logarithms hold eventually. -/
theorem Results.eventually_large  : ∀ᶠ L : ℝ in atTop, large L :=
  SparseSurgery.eventually_large

/-- Algebraic identity for the second scale. -/
theorem Results.unit_eq {L : ℝ} (h : large L) : 2*log L*unitScale L^2=L :=
  SparseSurgery.unit_eq h

/-- An explicit lower bound in logarithmic units. -/
theorem Results.unit_ge {L : ℝ} (h : large L) : 100*log L ≤ unitScale L :=
  SparseSurgery.unit_ge h

/-- The second scale diverges. -/
theorem Results.unit_top  : Tendsto unitScale atTop atTop :=
  SparseSurgery.unit_top

/-- Size and separation of the two logarithmic thresholds. -/
theorem Results.height_bounds {L : ℝ} (h : large L) :
    log L*unitScale L + unitScale L ≤ height L ∧ height L ≤ 2*log L*unitScale L ∧
    100 ≤ unitScale L ∧ 2*height L ≤ L :=
  SparseSurgery.height_bounds h

/-- The tilt times the log threshold has two explicit bounds. -/
theorem Results.tilt_range {L : ℝ} (h : large L) :
    log L / 2 ≤ height L/L * height L ∧
    2*(height L/L * height L) ≤ log L + log (log L) - 13 :=
  SparseSurgery.tilt_range h

/-- Exponential cost of the chosen tilt. -/
theorem Results.tilted_exp {L : ℝ} (h : large L) :
    exp (height L/L * height L) ≤ log L*unitScale L/150 :=
  SparseSurgery.tilted_exp h

/-- Total logarithmic Euler cost at the endpoint. -/
theorem Results.endpoint_euler {L : ℝ} (h : large L) :
    log (∏ p ∈ ⌊exp (height L)⌋₊.primesLE,(1+(p:ℝ)^(height L/L-1))) ≤
      2*unitScale L/3 :=
  SparseSurgery.endpoint_euler h

/-- The improved scale exceeds any fixed multiple of the published one. -/
theorem Results.beats_fixed  (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C*exp (√(L*log L/2)) ≤ (lengthAt L:ℝ) :=
  SparseSurgery.beats_fixed C

/-- Length, half-interval bound and reciprocal cost. -/
theorem Results.length_bound {L : ℝ} (h : large L) :
    1 ≤ lengthAt L ∧ 2*(lengthAt L:ℝ) ≤ exp L ∧
    (lengthAt L:ℝ)/exp (height L) ≤ exp (-unitScale L) :=
  SparseSurgery.length_bound h

/-- An explicit exponential saving survives multiplication by the block length. -/
theorem Results.scarce {L : ℝ} (h : large L) :
    (lengthAt L:ℝ) * (#(bad (2*exp L) (exp (height L))):ℝ) ≤
      exp L * exp (-unitScale L/4) :=
  SparseSurgery.scarce h

/-- Every excluded start is charged to a deficient integer and an offset. -/
theorem Results.count_starts {N m : ℕ} (hn : 0<N) (hm : 2*m ≤ N) (Y : ℝ) :
    N/2+1 ≤ #(good N m Y)+m * #(bad (2*(N:ℝ)) Y) :=
  SparseSurgery.count_starts hn hm Y

/-- A quarter of N starts suffice even at the improved scale. -/
theorem Results.many_starts {N : ℕ} (h : large (log N)) :
    N < 4*#(good N (lengthAt (log N)) (exp (height (log N)))) :=
  SparseSurgery.many_starts h

/-- Larger than the block length suffices for privacy. -/
theorem Results.private_site {m a p i j : ℕ} (hi : i<m) (hj : j<m) (hp : m≤p) (ha : p∣a+i) (hb : p∣a+j) :
    i=j :=
  SparseSurgery.private_site hi hj hp ha hb

/-- Finite switches preserve complete multiplicativity and the sign convention. -/
theorem Results.flip_signs {f : ℕ → ℤ} (hf : Signs f) (E : Finset ℕ) : Signs (flip E f) :=
  SparseSurgery.flip_signs hf E

/-- The prime budget of a switch is bounded by the reciprocal mass of its support. -/
theorem Results.flip_price  (f : ℕ → ℤ) (E : Finset ℕ) :
    Budget f (flip E f) (harmonicMass E) :=
  SparseSurgery.flip_price f E

/-- Flipping the image of the errors repairs the pattern. -/
theorem Results.repair_image {f : ℕ → ℤ} {Y : ℝ} {ι : Type} (hf : Signs f) (I : Finset ι) (x : ι → ℕ) (w : ι → ℤ)
    (p : ι → ℕ) (hw : ∀ i ∈ I, w i=1 ∨ w i= -1)
    (hp : ∀ i ∈ I, p i ∈ (x i).primeFactors ∧ Odd ((x i).factorization (p i)) ∧ Y<p i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, p j ∣ x i → j=i) :
    ∀ i ∈ I, flip ((errors I x w f).image p) f (x i) = w i :=
  SparseSurgery.repair_image hf I x w p hw hp hsep

/-- Simultaneous repair for any finite family of labelled sites, including many blocks. -/
theorem Results.repair {f : ℕ → ℤ} {Y : ℝ} {ι : Type} (hf : Signs f) (I : Finset ι) (x : ι → ℕ) (w : ι → ℤ)
    (p : ι → ℕ) (hw : ∀ i ∈ I, w i=1 ∨ w i= -1)
    (hp : ∀ i ∈ I, p i ∈ (x i).primeFactors ∧ Odd ((x i).factorization (p i)) ∧ Y<p i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, p j ∣ x i → j=i) :
    ∃ E : Finset ℕ, (∀ q ∈ E, q.Prime ∧ Y<q) ∧ #E ≤ #(errors I x w f) ∧
      ∀ i ∈ I, flip E f (x i) = w i :=
  SparseSurgery.repair hf I x w p hw hp hsep

/-- A bound on all finite expenditures controls the full series. -/
theorem Results.full_cost {f g : ℕ → ℤ} {r : ℝ} (h : Budget f g r) :
    Summable (charge f g) ∧ (∑' p, charge f g p) ≤ r :=
  SparseSurgery.full_cost h

/-- Finiteness of the budget is equivalent to summability. -/
theorem Results.budget_iff  (f g : ℕ → ℤ) :
    (∃ r, Budget f g r) ↔ Summable (charge f g) :=
  SparseSurgery.budget_iff f g

/-- A finite set of changed primes controls the tail uniformly in the finite test set. -/
theorem Results.frontier {f g : ℕ → ℤ} {r s : ℝ} (h : Budget f g r) (hs : 0<s) :
    ∃ E : Finset ℕ, (∀ p ∈ E, p.Prime ∧ f p ≠ g p) ∧
      ∀ P : Finset ℕ, Disjoint P E → price f g P ≤ s :=
  SparseSurgery.frontier h hs

/-- Triangle inequality for prime expenditures. -/
theorem Results.triangle {f g k : ℕ → ℤ} {r s : ℝ} (h : Budget f g r) (h' : Budget g k s) : Budget f k (r+s) :=
  SparseSurgery.triangle h h'

/-- Cost bound for an arbitrary finite change wholly above a real threshold. -/
theorem Results.cost_above  {E : Finset ℕ} {Y : ℝ} (hy : 0<Y) (hp : ∀ p : ℕ, p ∈ E → Y<p) :
    harmonicMass E ≤ (#E:ℝ) / Y :=
  SparseSurgery.cost_above hy hp

/-- A frozen sequence of prefixes determines a completely multiplicative sign function. -/
theorem Results.diagonal_signs {X : ℕ → ℕ} {u : ℕ → ℕ → ℤ} (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n) (hu : ∀ i, Signs (u i)) :
    Signs (fun n => u n n) :=
  SparseSurgery.diagonal_signs hx ha hu

/-- Geometrically decreasing stage costs give a single global bound. -/
theorem Results.diagonal_cost {X : ℕ → ℕ} {u : ℕ → ℕ → ℤ} {ε : ℝ} (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n)
    (he : 0<ε) (hb : ∀ i, Budget (u i) (u (i+1)) (ε/2^(i+2))) :
    Budget (u 0) (fun n => u n n) (ε/2) :=
  SparseSurgery.diagonal_cost hx ha he hb

/-- Arbitrarily late local tests can be met along one sequence, with one summable change. -/
theorem Results.diagonal {f : ℕ → ℤ} {ε : ℝ} {D : Set ℕ} {A : ℕ → (ℕ → ℤ) → Prop} (hl : Local A) (hr : Reachable D A)
    (hf : Signs f) (T : ℕ) (he : 0<ε) (B : ℕ → ℕ) :
    ∃ g : ℕ → ℤ, Signs g ∧ Budget f g (ε/2) ∧ (∀ n≤T, g n=f n) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ ∀ i, X i ∈ D ∧ B i < X i ∧ A (X i) g :=
  SparseSurgery.diagonal hl hr hf T he B

/-- A fixed location works for all words on the same block. -/
theorem Results.implement {f : ℕ → ℤ} {a m : ℕ} {Y : ℝ} (hf : Signs f) (ha : available a m Y) (w : ℕ → ℤ)
    (hw : ∀ j < m, w j=1 ∨ w j= -1) (hy : 0<Y) (hm : m≤Y) :
    ∃ g : ℕ → ℤ, Signs g ∧ Budget f g (m/Y) ∧
      (∀ n : ℕ, (n:ℝ)≤Y → g n=f n) ∧ ∀ j<m, g (a+j)=w j :=
  SparseSurgery.implement hf ha w hw hy hm

/-- Every sufficiently large scale admits a common location for all targets. -/
theorem Results.feasible {f : ℕ → ℤ} (hf : Signs f) (T : ℕ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ N : ℕ in atTop, T<N ∧ ∃ a : ℕ, N≤a ∧ a+lengthAt (log N)≤2*N ∧
    ∀ m : ℕ, m ≤ lengthAt (log N) → ∀ w : ℕ → ℤ, (∀ j<m, w j=1 ∨ w j= -1) →
      ∃ g, Signs g ∧ Budget f g r ∧ (∀ x ≤ T, g x = f x) ∧ (∀ j<m, g (a+j)=w j) :=
  SparseSurgery.feasible hf T hr

/-- Arbitrary cofinal choices of the allowed scales. Only those scales need admissible words. -/
theorem Results.reach  {D : Set ℕ} {m : ℕ → ℕ} {w : ℕ → ℕ → ℤ}
    (ha : ∃ᶠ N : ℕ in atTop, N ∈ D ∧ m N ≤ lengthAt (log N) ∧
      ∀ j<m N, w N j=1 ∨ w N j= -1) :
    Reachable D (occurs m w) :=
  SparseSurgery.reach ha

/-- Repetitions cancel exactly, also for overlapping words. -/
theorem Results.obs_mul {f : ℕ → ℤ} (hf : Signs f) (A B : Finset ℕ) (n : ℕ) :
    obs f A n * obs f B n = obs f (symmDiff A B) n :=
  SparseSurgery.obs_mul hf A B n

/-- Distinct translates of a nonempty observation have vanishing inner product. -/
theorem Results.shifted_pair {f : ℕ → ℤ} {A : Finset ℕ} {i j : ℕ} (hf : Signs f) (hn : Normal f) (ha : A.Nonempty) (h : i ≠ j) :
    Vanishes (fun n => obs f A (n+i)*obs f A (n+j)) :=
  SparseSurgery.shifted_pair hf hn ha h

/-- Squared norm of a short sum of translates under an entrywise Gram bound. -/
theorem Results.square_sum  (u : ℕ → ℕ → ℝ) (K N : ℕ) (hK : 0<K)
    (h : ∀ i ∈ range K, ∀ j ∈ range K,
      (∑ n ∈ range N, u i n * u j n) ≤ (if i=j then (N:ℝ) else 0)+(N:ℝ)/K) :
    (∑ n ∈ range N, (∑ i ∈ range K, u i n)^2) ≤ K*(2*(N:ℝ)) :=
  SparseSurgery.square_sum u K N hK h

/-- The second moment of a sum of shifts grows at most linearly in their number. -/
theorem Results.translates {f : ℕ → ℤ} {A : Finset ℕ} {K q : ℕ} (hf : Signs f) (hn : Normal f) (ha : A.Nonempty)
    (hq : 0<q) (hK : 0<K) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ range N, (∑ i ∈ range K, obs f A (n+i*q))^2)
      ≤ K*(2*(N:ℝ)) :=
  SparseSurgery.translates hf hn ha hq hK

/-- Periodic bounded weights preserve cancellation, uniformly in the weight for fixed period. -/
theorem Results.periodic {f : ℕ → ℤ} {A : Finset ℕ} {w : ℕ → ℝ} {q : ℕ} (hf : Signs f) (hn : Normal f) (ha : A.Nonempty)
    (hq : 0<q) (hw : ∀ n, |w n|≤1) (hp : ∀ n i : ℕ, w (n+i*q)=w n) :
    Vanishes (fun n => w n*obs f A n) :=
  SparseSurgery.periodic hf hn ha hq hw hp

/-- The operation changes just the indicated prime signs. -/
theorem Results.flip_prime {p : ℕ} (hp : Nat.Prime p) (f : ℕ → ℤ) (E : Finset ℕ) :
    flip E f p = if p∈E then -f p else f p :=
  SparseSurgery.flip_prime hp f E

/-- A capped valuation on positive integers has the expected period. -/
theorem Results.capped {n p r : ℕ} (hp : Nat.Prime p) (hn : 0<n) (m : ℕ) (hd : p^r∣m) :
    min r ((n+m).factorization p) = min r (n.factorization p) :=
  SparseSurgery.capped hp hn m hd

/-- The entire observation mask is periodic. -/
theorem Results.mask_periodic {E : Finset ℕ} (hp : ∀ p ∈ E,Nat.Prime p) (r : ℕ) (A : Finset ℕ) (n i : ℕ) :
    wordMask E A r (n+i*(∏ p ∈ E,p^r)) = wordMask E A r n :=
  SparseSurgery.mask_periodic hp r A n i

/-- Agreement at sites avoiding both kinds of bad multiples. -/
theorem Results.mask_cancel {f g : ℕ → ℤ} {n r : ℕ} {E : Finset ℕ} (hf : Signs f) (hg : Signs g) (hn : 0<n)
    (hc : ∀ p ∈ E, p.Prime ∧ f p≠g p) (hv : ∀ p ∈ E, ¬p^r∣n)
    (ht : ∀ p : ℕ, Nat.Prime p → p∣n → f p≠g p → p∈E) :
    (g n:ℝ) = mask E r n * f n :=
  SparseSurgery.mask_cancel hf hg hn hc hv ht

/-- The error is paid at each actual multiple. There is no infinite sum of boundary errors. -/
theorem Results.mismatch_bound {f g : ℕ → ℤ} {E : Finset ℕ} {δ : ℝ} (hf : Signs f) (hg : Signs g)
    (hc : ∀ p ∈ E, p.Prime ∧ f p≠g p)
    (ht : ∀ P : Finset ℕ, Disjoint P E → price f g P ≤ δ) (r N : ℕ) :
    (#(mismatches f g E r N):ℝ) ≤ N*(δ + (#E:ℝ)/(2:ℝ)^r) :=
  SparseSurgery.mismatch_bound hf hg hc ht r N

/-- The cost of the periodic replacement is uniformly small on every prefix. -/
theorem Results.small_mismatch {f g : ℕ → ℤ} {δ : ℝ} (hf : Signs f) (hg : Signs g) {M : ℝ} (hm : Budget f g M)
    (hd : 0<δ) :
    ∃ E : Finset ℕ, (∀ p ∈ E, Nat.Prime p) ∧ ∃ r : ℕ, ∀ N : ℕ,
      (#(mismatches f g E r N):ℝ) ≤ N*δ :=
  SparseSurgery.small_mismatch hf hg hm hd

/-- At most one discarded start per offset and failed site. -/
theorem Results.approximate_words {f g : ℕ → ℤ} (hf : Signs f) (hg : Signs g) (E A : Finset ℕ) (r N B : ℕ)
    (hb : ∀ a ∈ A, a≤B) :
    |(∑ n ∈ range N,obs g A n) - ∑ n ∈ range N,wordMask E A r n*obs f A n| ≤
    2 * (#A:ℝ) * #(mismatches f g E r (N+B)) :=
  SparseSurgery.approximate_words hf hg E A r N B hb

/-- Theorem 2.1, with no probabilistic independence assumption. -/
theorem Results.stability {f g : ℕ → ℤ} (hf : Signs f) (hg : Signs g) (h : Summable (charge f g)) :
    Normal f ↔ Normal g :=
  SparseSurgery.stability hf hg h

/-- The strengthened word theorem allows any prescribed cofinal set of scales. -/
theorem Results.long_words {f : ℕ → ℤ} (hf : Signs f) {D : Set ℕ} {m : ℕ → ℕ} {w : ℕ → ℕ → ℤ}
    (ha : ∃ᶠ N : ℕ in atTop, N ∈ D ∧ m N ≤ lengthAt (log N) ∧
      ∀ j<m N, w N j=1 ∨ w N j= -1)
    (T : ℕ) {ε : ℝ} (he : 0<ε) (B : ℕ → ℕ) :
    ∃ g : ℕ → ℤ, Signs g ∧ Summable (charge f g) ∧ (∑' p, charge f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T, g n=f n) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ ∀ i, X i ∈ D ∧ B i < X i ∧ occurs m w (X i) g :=
  SparseSurgery.long_words hf ha T he B

/-- Theorem 2.4 at every fixed multiple of the original scale. -/
theorem Results.prescribed {f : ℕ → ℤ} (hf : Signs f) (m : ℕ → ℕ) (w : ℕ → ℕ → ℤ) {C : ℝ} (hc : 0<C)
    (ha : ∀ᶠ N : ℕ in atTop, (m N:ℝ) ≤ C*published N ∧ ∀ j<m N, w N j=1 ∨ w N j= -1)
    (T : ℕ) {ε : ℝ} (he : 0<ε) (B : ℕ → ℕ) :
    ∃ g : ℕ → ℤ, Signs g ∧ Summable (charge f g) ∧ (∑' p, charge f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T, g n=f n) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ ∀ i, (∃ j : ℕ, X i = 2^j) ∧ B i < X i ∧ occurs m w (X i) g :=
  SparseSurgery.prescribed hf m w hc ha T he B

/-- Local multiples are counted relative to the first actual multiple. -/
theorem Results.in_cell {p : ℕ} (_hp : 0<p) (b D : ℕ) :
    (#((Ico b (b+D)).filter fun n => p∣n):ℝ) ≤ (D:ℝ)/p+1 :=
  SparseSurgery.in_cell _hp b D

/-- Total cost of reserving prime coordinates from previous cells. -/
theorem Results.blocked_le {Y : ℝ} {F : Finset ℕ} (b D : ℕ) (hy : 0<Y) (hf : ∀ p : ℕ, p∈F → Y<p) :
    (#(blocked F b D):ℝ) ≤ #F*((D:ℝ)/Y+1) :=
  SparseSurgery.blocked_le b D hy hf

/-- A block can be placed in any cell once the local exclusions fit. -/
theorem Results.place {b D N m : ℕ} {Y : ℝ} {F : Finset ℕ} (hb : 0<b) (hu : b+D≤2*N+1) (hm : m≤D) (hy : 0<Y)
    (hf : ∀ p : ℕ, p∈F → Y<p) (hl : loss N D m (#F) Y < (D:ℝ)-m+1) :
    ∃ a : ℕ, b≤a ∧ a+m≤b+D ∧ available a m Y ∧
      ∀ p∈F, ∀ j<m, ¬p∣a+j :=
  SparseSurgery.place hb hu hm hy hf hl

/-- Repairing an earlier block preserves every witness that avoids its pivots. -/
theorem Results.preserve {D m b : ℕ} {g w : ℕ → ℤ} {F Q E : Finset ℕ} (h : Witness (F ∪ Q) b D m w g) (he : E⊆Q) :
    Witness F b D m w (flip E g) :=
  SparseSurgery.preserve h he

/-- Only the chosen pivots of earlier cells need to be reserved. The cells may overlap. -/
theorem Results.triangular {D N m k : ℕ} {Y : ℝ} {f : ℕ → ℤ} {F : Finset ℕ} {ι : Type} (hf : Signs f) (I : Finset ι) (x : ι→ℕ) (w : ι→ℕ→ℤ)
    (hcell : ∀ i ∈ I, 0<x i ∧ x i+D≤2*N+1)
    (hw : ∀ i ∈ I, ∀ j<m, w i j=1 ∨ w i j= -1)
    (hm : m ≤ D) (hy : m<Y) (hl : loss N D m k Y < (D:ℝ)-m+1)
    (hF : ∀ p : ℕ, p∈F → Y<p) (hb : #F+#I*m ≤ k+m) :
    ∃ g E, Signs g ∧ Supported f g E ∧ (∀ p∈E, p.Prime ∧ Y<p) ∧ #E ≤ #I*m ∧
      ∀ i ∈ I, Witness F (x i) D m (w i) g :=
  SparseSurgery.triangular hf I x w hcell hw hm hy hl hF hb

/-- Weighted expenditure bounds the entire series. -/
theorem Results.cap_sum {f g : ℕ → ℤ} {r σ : ℝ} (hc : Cap σ f g r) :
    Summable (fee σ f g) ∧ (∑' p,fee σ f g p) ≤ r :=
  SparseSurgery.cap_sum hc

/-- Every budget with exponent at most one controls reciprocal expenditure. -/
theorem Results.cap_budget {f g : ℕ → ℤ} {r σ : ℝ} (hs : σ ≤ 1) (hc : Cap σ f g r) : Budget f g r :=
  SparseSurgery.cap_budget hs hc

/-- Weighted cost of a finite set of large prime changes. -/
theorem Results.supported_cap {f g : ℕ → ℤ} {σ Y : ℝ} {k : ℕ} {E : Finset ℕ} (h : Supported f g E) (hs : 0≤σ)
    (hy : 0<Y) (he : ∀ p : ℕ, p∈E → Y<p) (hk : #E≤k) :
    Cap σ f g (k*Y^(-σ)) :=
  SparseSurgery.supported_cap h hs hy he hk

/-- Strengthened Lemma 2.5. A power budget for every fixed nonnegative exponent. -/
theorem Results.distributed {f : ℕ → ℤ} {Y : ℝ} {N D m : ℕ} {ι : Type} (hf : Signs f) (I : Finset ι) (x : ι→ℕ) (w : ι→ℕ→ℤ)
    (hcell : ∀ i ∈ I, 0<x i ∧ x i+D≤2*N+1)
    (hw : ∀ i ∈ I, ∀ j<m, w i j=1 ∨ w i j= -1)
    (hm : m ≤ D) (hy : m<Y)
    (hl : loss N D m ((#I-1)*m) Y < (D:ℝ)-m+1) :
    ∃ g E, Signs g ∧ Supported f g E ∧ (∀ p∈E, p.Prime ∧ Y<p) ∧ #E ≤ #I*m ∧
      (∀ i ∈ I, Witness ∅ (x i) D m (w i) g) ∧
      (∀ n : ℕ, (n:ℝ)≤Y → g n=f n) ∧
      ∀ σ : ℝ, 0≤σ → Cap σ f g (((#I*m:ℕ):ℝ)*Y^(-σ)) :=
  SparseSurgery.distributed hf I x w hcell hw hm hy hl

/-- A common output for all exponents eventually dominating the schedule. -/
theorem Results.simultaneous {f : ℕ → ℤ} {ε σ : ℝ} {A : ℕ → (ℕ → ℤ) → Prop} (hl : Local A) (s : ℕ → ℝ)
    (hs : ∀ i, s i ≤ σ) (hr : ∀ i, Cheap A (s i))
    (hf : Signs f) (T : ℕ) (he : 0<ε) (B : ℕ → ℕ) :
    ∃ g : ℕ → ℤ, Signs g ∧ Cap σ f g (ε/2) ∧ (∀ n≤T, g n=f n) ∧
      (∀ τ : ℝ, 0<τ → (∀ᶠ i in atTop, s i ≤ τ) → Summable (fee τ f g)) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ ∀ i, B i < X i ∧ A (X i) g :=
  SparseSurgery.simultaneous hl s hs hr hf T he B

/-- Each internal guard supplies a different counted start. -/
theorem Results.burst_count {g : ℕ → ℤ} {x a H ℓ q : ℕ} (hl : 0<ℓ) (ha : x≤a) (hb : a+sites ℓ q ≤ x+H)
    (hw : ∀ j<sites ℓ q, g (a+j)=burst ℓ j) :
    q ≤ #(beginnings g x H ℓ) :=
  SparseSurgery.burst_count hl ha hb hw

/-- Every window of at least twice the cell width contains a full cell. -/
theorem Results.full_cell {x H D N : ℕ} (hd : 0<D) (hh : 2*D≤H) (hx : N≤x) (hu : x+H≤2*N+1) :
    ∃ i ∈ range ((N+1)/D), x ≤ N+i*D ∧ N+i*D+D ≤ x+H :=
  SparseSurgery.full_cell hd hh hx hu

/-- From one prescribed burst per cell to all moving origins, including the right endpoint. -/
theorem Results.cover {g : ℕ → ℤ} {x H ℓ q D N : ℕ} (hl : 0<ℓ) (hd : 0<D) (hh : 2*D ≤ H)
    (hw : ∀ i ∈ range ((N+1)/D), Witness ∅ (N+i*D) D (sites ℓ q) (burst ℓ) g)
    (hx : N≤x) (hu : x+H≤2*N+1) :
    q ≤ #(beginnings g x H ℓ) :=
  SparseSurgery.cover hl hd hh hw hx hu

/-- Euler-product cost under the reciprocal rescaling of the tilt and log cutoff. -/
theorem Results.power_euler {L c : ℝ} (h : large L) (hc : 0<c) (hc' : c≤1) :
    log (∏ p ∈ ⌊cutoff L c⌋₊.primesLE, (1+(p:ℝ)^(c*height L/L-1))) ≤
    2*unitScale L/3 - log c :=
  SparseSurgery.power_euler h hc hc'

/-- The defective set remains small at the power-dependent threshold. -/
theorem Results.power_scarce {L c : ℝ} (h : large L) (hc : 0<c) (hc' : c≤1)
    (hs : -log c ≤ unitScale L/4) :
    (#(bad (2*exp L) (cutoff L c)):ℝ) ≤ exp (L-c*height L+unitScale L) :=
  SparseSurgery.power_scarce h hc hc' hs

/-- Simultaneous bounds for the three placement losses and the power cost. -/
theorem Results.power_bounds {L c : ℝ} (h : large L) (hc : 0<c) (hc' : c≤1)
    (hs : -log c ≤ unitScale L/4) :
    (8*room L*(#(bad (2*exp L) (cutoff L c)):ℝ))*capacity L c ≤ exp L ∧
    8*capacity L c*(room L)^2 ≤ cutoff L c ∧
    (8*capacity L c*(room L)^2)*capacity L c ≤ exp L ∧
    capacity L c*room L*(cutoff L c)^(-(c^2)) ≤ exp (-unitScale L) :=
  SparseSurgery.power_bounds h hc hc' hs

/-- The entire exclusion and cost calculation needs only three length tests. -/
theorem Results.pack {N D m : ℕ} {c : ℝ} (hc : 0<c) (hc' : c≤1) (h : large (log N)) (hs : -log c ≤ unitScale (log N)/4)
    (hd : 0<D) (hd' : D≤N) (hm : (m:ℝ)≤room (log N))
    (hw : (N:ℝ)+1≤D*capacity (log N) c) :
    m≤D ∧ (m:ℝ)<cutoff (log N) c ∧
    loss N D m (((N+1)/D-1)*m) (cutoff (log N) c) < (D:ℝ)-m+1 ∧
      ((((N+1)/D)*m:ℕ):ℝ)*(cutoff (log N) c)^(-(c^2)) ≤ exp (-unitScale (log N)) :=
  SparseSurgery.pack hc hc' h hs hd hd' hm hw

/-- A single guarded program freezes every site through the threshold. -/
theorem Results.pack_window {N D : ℕ} {c : ℝ} (hc : 0<c) (hc' : c≤1) (h : large (log N)) (hs : -log c ≤ unitScale (log N)/4)
    (hd : 0<D) (hd' : D≤N) (hw : (N:ℝ)+1≤D*capacity (log N) c)
    {H ℓ q : ℕ} (hm : (sites ℓ q:ℝ)≤room (log N)) (hh : 2*D≤H) (hl : 0<ℓ)
    {f : ℕ → ℤ} (hf : Signs f) :
    ∃ g, Signs g ∧ (∃ E, Supported f g E) ∧ Cap (c^2) f g (exp (-unitScale (log N))) ∧
      (∀ n : ℕ, (n:ℝ)≤cutoff (log N) c → g n=f n) ∧
      ∀ x : ℕ, N≤x → x+H≤2*N+1 → q ≤ #(beginnings g x H ℓ) :=
  SparseSurgery.pack_window hc hc' h hs hd hd' hw hm hh hl hf

/-- Elementary growth of the guaranteed count. -/
theorem Results.quota_margin {L : ℝ} (h : large L) :
    2*L+2 ≤ exp (unitScale L/8) :=
  SparseSurgery.quota_margin h

/-- Exact rounding to a power of two and verification of the length inequalities. -/
theorem Results.dyadic {c a : ℝ} {N : ℕ} (h : large (log N)) (_hc : 0<c) (hc' : c≤1) (ha : 0≤a)
    (hmax : a+4 ≤ c*height (log N)-2*unitScale (log N)) :
    0<order (log N) a ∧ 0<window (log N) a / 2 ∧ window (log N) a ≤ N ∧
      (N:ℝ)+1 ≤ ((window (log N) a/2:ℕ):ℝ)*capacity (log N) c ∧
      (sites (order (log N) a) (quota (log N)):ℝ) ≤ room (log N) :=
  SparseSurgery.dyadic h _hc hc' ha hmax

/-- Every admissible deficit gives arbitrarily late and cheap programs. -/
theorem Results.cheap_program {a : ℝ → ℝ} {c : ℝ} (hc : 0<c) (hc' : c≤1) (ha : Fits a c) :
    Cheap (Program a) (c^2) :=
  SparseSurgery.cheap_program hc hc' ha

/-- Simultaneous dyadic programs on one output at a fixed power exponent. -/
theorem Results.constant_power {a : ℝ → ℝ} {σ ε : ℝ} {f : ℕ → ℤ} (hs : 0<σ) (hs' : σ≤1) (ha : Fits a (√σ)) (hf : Signs f)
    (he : 0<ε) (T : ℕ) (B : ℕ → ℕ) :
    ∃ g, Signs g ∧ Summable (fee σ f g) ∧ (∑' p,fee σ f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T,g n=f n) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ ∀ i, B i<X i ∧ Program a (X i) g :=
  SparseSurgery.constant_power hs hs' ha hf he T B

/-- Programs at every positive power cost on the same output. -/
theorem Results.all_powers {a : ℝ → ℝ} {ε : ℝ} {f : ℕ → ℤ} (ha : ∀ c : ℝ,0<c → c≤1 → Fits a c) (hf : Signs f)
    (he : 0<ε) (T : ℕ) (B : ℕ → ℕ) :
    ∃ g, Signs g ∧ Summable (charge f g) ∧ (∑' p,charge f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T,g n=f n) ∧ (∀ τ : ℝ, 0<τ → Summable (fee τ f g)) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ ∀ i, B i<X i ∧ Program a (X i) g :=
  SparseSurgery.all_powers ha hf he T B

/-- The explicit unit Poisson masses sum to one. -/
theorem Results.normalized  : HasSum atom 1 :=
  SparseSurgery.normalized

/-- The difference of the probabilities of any count event is bounded by one. -/
theorem Results.event_le  (P : Finset ℕ) (z : ℕ → ℕ) (A : Set ℕ) :
    |observed P z A-poisson A|≤1 :=
  SparseSurgery.event_le P z A

/-- Every divergent origin-wise lower bound yields the maximal possible TV discrepancy. -/
theorem Results.law_bound  (P : Finset ℕ) (z : ℕ→ℕ) (q : ℕ) (hP : P.Nonempty)
    (hz : ∀ x ∈ P, q ≤ z x) :
    (q:ℝ)≤mean P z ∧ (∑ k ∈ range q,atom k) ≤ tv P z ∧ tv P z ≤ 1 :=
  SparseSurgery.law_bound P z q hP hz

/-- Total variation tends to one and the mean tends to infinity on the very same sequence. -/
theorem Results.divergence  {a : ℝ → ℝ} {g : ℕ → ℤ} {X : ℕ → ℕ} (hx : StrictMono X)
    (hp : ∀ i, Program a (X i) g) : Diverges a g X :=
  SparseSurgery.divergence hx hp

/-- The new quota implies the source logarithmic count. -/
theorem Results.program_many {a : ℝ → ℝ} {g : ℕ → ℤ} {N : ℕ} (hp : Program a N g) : many a N g :=
  SparseSurgery.program_many hp

/-- The new window threshold goes beyond the old endpoint by an unbounded logarithmic margin. -/
theorem Results.edge_gap {c : ℝ} (hc : 0<c) :
    ∀ᶠ L in atTop, c*log L*unitScale L+unitScale L ≤ edge c L :=
  SparseSurgery.edge_gap hc

/-- The enlarged deficit fits the packing conditions. -/
theorem Results.at_edge {c : ℝ} (hc : 0<c) : Fits (edge c) c :=
  SparseSurgery.at_edge hc

/-- The boundary coefficient α = √(σ/2) is included. -/
theorem Results.fits_deficit {σ α : ℝ} (hs : 0<σ) (ha : 0≤α) (hc : α≤√(σ/2)) :
    Fits (deficit α) (√σ) :=
  SparseSurgery.fits_deficit hs ha hc

/-- Every deficit up to √L works simultaneously for the full family of positive powers. -/
theorem Results.fits_small {c : ℝ} {a : ℝ → ℝ} (hc : 0<c) (ha : ∀ᶠ L in atTop, 0≤a L ∧ a L≤√L) :
    Fits a c :=
  SparseSurgery.fits_small hc ha

/-- Theorem 2.6 with the endpoint, higher counts and dyadic scales. -/
theorem Results.excess {σ α ε : ℝ} {f : ℕ → ℤ} (hs : 0<σ) (hs' : σ≤1) (ha : 0≤α) (hc : α≤√(σ/2))
    (hf : Signs f) (he : 0<ε) (T : ℕ) (B : ℕ → ℕ) :
    ∃ g, Signs g ∧ Summable (fee σ f g) ∧ (∑' p,fee σ f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T,g n=f n) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ Diverges (deficit α) g X ∧
        ∀ i, B i<X i ∧ Program (deficit α) (X i) g ∧ many (deficit α) (X i) g :=
  SparseSurgery.excess hs hs' ha hc hf he T B

/-- A single construction at the shorter window dictated by the new increase. -/
theorem Results.shorter {σ ε : ℝ} {f : ℕ → ℤ} (hs : 0<σ) (hs' : σ≤1) (hf : Signs f) (he : 0<ε) (T : ℕ) (B : ℕ → ℕ) :
    ∃ g, Signs g ∧ Summable (fee σ f g) ∧ (∑' p,fee σ f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T,g n=f n) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ Diverges (edge (√σ)) g X ∧
        ∀ i, B i<X i ∧ Program (edge (√σ)) (X i) g :=
  SparseSurgery.shorter hs hs' hf he T B

/-- Proposition A.1 holds with any exponent from zero through one half, including one third. -/
theorem Results.appendix {ε : ℝ} {f : ℕ → ℤ} {d : ℝ} (hd : d ≤ 1/2) (hf : Signs f)
    (he : 0<ε) (T : ℕ) (B : ℕ → ℕ) :
    ∃ g, Signs g ∧ Summable (charge f g) ∧ (∑' p,charge f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T,g n=f n) ∧ (∀ τ : ℝ, 0<τ → Summable (fee τ f g)) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ Diverges (fun L => L^d) g X ∧
        ∀ i, B i<X i ∧ Program (fun L => L^d) (X i) g ∧ many (fun L => L^d) (X i) g :=
  SparseSurgery.appendix hd hf he T B

/-- Closed metric balls admit an equivalent test by finite sums. -/
theorem Results.cap_exact  (σ : ℝ) (f g : ℕ → ℤ) (r : ℝ) :
    Cap σ f g r ↔ Summable (fee σ f g) ∧ (∑' p,fee σ f g p) ≤ r :=
  SparseSurgery.cap_exact σ f g r

/-- Small enough balls preserve arbitrarily long initial segments. -/
theorem Results.small_ball {σ : ℝ} {f g : ℕ → ℤ} {T : ℕ} (hs : 0≤σ) (hf : Signs f) (hg : Signs g)
    (h : Cap σ f g (((T:ℝ)+1)^(-σ)/2)) :
    ∀ n≤T,g n=f n :=
  SparseSurgery.small_ball hs hf hg h

/-- Zero prime distance implies equality. -/
theorem Results.separated {σ : ℝ} {f g : ℕ → ℤ} (hs : 0≤σ) (hf : Signs f) (hg : Signs g) (h : Cap σ f g 0) : f=g :=
  SparseSurgery.separated hs hf hg h

/-- Normality holds everywhere in the given component. -/
theorem Results.family_normal {σ : ℝ} {f g : ℕ → ℤ} (hs : σ≤1) (hf : Signs f) (hn : Normal f) (hg : g∈family σ f) :
    Normal g :=
  SparseSurgery.family_normal hs hf hn hg

/-- Every Cauchy sequence stabilizes site by site and converges in the power metric. -/
theorem Results.complete {σ : ℝ} {f : ℕ → ℤ} (hs : 0≤σ) (v : ℕ → ℕ → ℤ) (hv : ∀ i,v i∈family σ f)
    (hc : IsCauchy σ v) :
    ∃ g ∈ family σ f, (∀ n, ∀ᶠ i in atTop, v i n=g n) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, Cap σ (v i) g ε :=
  SparseSurgery.complete hs v hv hc

/-- Finite modifications form a countable dense subset of the entire class. -/
theorem Results.separable {σ : ℝ} {f : ℕ → ℤ} (hs : 0≤σ) (hf : Signs f) :
    (finiteOrbit f).Countable ∧ finiteOrbit f ⊆ family σ f ∧
      DenseIn σ f (finiteOrbit f) :=
  SparseSurgery.separable hs hf

/-- Every local recurrence property admitting arbitrarily cheap extensions is residual. -/
theorem Results.category {σ : ℝ} (hs : 0≤σ) (f : ℕ → ℤ) {A : ℕ → (ℕ → ℤ) → Prop}
    (hl : Local A) (hc : Cheap A σ) : Residual σ f (Recurrent A) :=
  SparseSurgery.category hs f hl hc

/-- Proposition 2.7 for words, at the enlarged scale and with the relative topology. -/
theorem Results.residual_words  (f : ℕ → ℤ) {m : ℕ → ℕ} {w : ℕ → ℕ → ℤ}
    (ha : ∃ᶠ N : ℕ in atTop, m N ≤ lengthAt (log N) ∧
      ∀ j<m N, w N j=1 ∨ w N j= -1) : Residual 1 f (Recurrent (occurs m w)) :=
  SparseSurgery.residual_words f ha

/-- Proposition 2.7 for moving counts at every individually fixed deficit that fits. -/
theorem Results.residual_excess {σ : ℝ} (f : ℕ → ℤ) {a : ℝ → ℝ} (hs : 0<σ) (hs' : σ≤1)
    (ha : Fits a (√σ)) : Residual σ f (Recurrent (Program a)) :=
  SparseSurgery.residual_excess f hs hs' ha

/-- Conversion between the two square-root scales. -/
theorem Results.base_identity {L : ℝ} (h : large L) : baseScale L = √2*log L*unitScale L :=
  SparseSurgery.base_identity h

/-- A direct finite estimate at arbitrary fixed positive dilations. -/
theorem Results.all_cutoffs {c L : ℝ} (h : large L) (hc : 0<c) (hu' : 2*c≤unitScale L)
    (hs : -log (min c 1)≤unitScale L/4) :
    (#(bad (4*exp L) (cutoff L c)):ℝ) ≤ exp (L-c*height L+unitScale L) :=
  SparseSurgery.all_cutoffs h hc hu' hs

/-- Final estimate of Lemma 2.2, with a negative explicit remainder instead of the little-o term. -/
theorem Results.fixed_d {d : ℝ} (hd : 0<d) :
    ∀ᶠ N : ℕ in atTop, (#(bad (4*(N:ℝ)) (exp (d*baseScale (log N)))):ℝ) ≤
      N * exp (-(baseScale (log N)/(2*d))-unitScale (log N)) :=
  SparseSurgery.fixed_d hd

/-- Every shorter block inherits the article's cutoff M (log N)² at the same starts. -/
theorem Results.more_pivots  {N m : ℕ} (h : large (log N)) (hm : m≤lengthAt (log N)) :
    N < 4*#(good N m ((m:ℝ)*(log N)^2)) :=
  SparseSurgery.more_pivots h hm

/-- The exact floor and ceiling convention of Lemma 2.3, with a positive fraction of starts. -/
theorem Results.original_pivots  {C : ℝ} (hC : 0<C) :
    ∀ᶠ N : ℕ in atTop, let m := ⌈C*(published N:ℝ)⌉₊
      N < 4*#(good N m ((m:ℝ)*(log N)^2)) :=
  SparseSurgery.original_pivots hC

/-- Binomial volume counts all masks up to the indicated weight. -/
theorem Results.ball_card  {ι : Type} (I : Finset ι) (k : ℕ) : #(ball I k) = volume (#I) k :=
  SparseSurgery.ball_card I k

/-- Any family of large prime columns can affect at most that many letters. -/
theorem Results.letter_count {E : Finset ℕ} (n b : ℕ) (h : ∀ p ∈ E,b≤p) : #(action n b E) ≤ #E :=
  SparseSurgery.letter_count n b h

/-- No union bound over global prime names is needed. -/
theorem Results.compression  (n b k : ℕ) : actions n b k ⊆ codes n b k :=
  SparseSurgery.compression n b k

/-- The local transformation count in Lemma 7.2. -/
theorem Results.actions_count  (n b k : ℕ) : #(actions n b k) ≤ volume (b+#b.primesLE) k :=
  SparseSurgery.actions_count n b k

/-- Collective-column estimate of Lemma 8.4. -/
theorem Results.heavy  (n b k : ℕ) :
    #((actions n b k).filter fun t => k < #t) ≤ volume (b+#b.primesLE) k-volume b k :=
  SparseSurgery.heavy n b k

/-- Every term in the binomial sum pays only for its own index. -/
theorem Results.choose_ratio {b k j : ℕ} (hk : k≤b) (hj : j≤k) (d : ℕ) :
    ((b+d).choose j:ℝ) ≤ (b.choose j:ℝ)*(1+(d:ℝ)/((b-k:ℕ)+1))^j :=
  SparseSurgery.choose_ratio hk hj d

/-- Full two-step ratio estimate, including k = 0 and k = b. -/
theorem Results.volume_ratio {b k : ℕ} (hk : k≤b) (d : ℕ) :
    (volume (b+d) k:ℝ)/volume b k ≤ (1+(d:ℝ)/((b-k:ℕ)+1))^k ∧
    (1+(d:ℝ)/((b-k:ℕ)+1))^k ≤ exp ((k:ℝ)*d/((b-k:ℕ)+1)) :=
  SparseSurgery.volume_ratio hk d

/-- Every fixed seed induces a permutation of the finite prefix space. -/
theorem Results.triangular_bits {S : Type} (K : Strategy S) (s : S) (n : ℕ) :
    Function.Bijective (truncate K s n) :=
  SparseSurgery.triangular_bits K s n

/-- Preserving the conditional law is stronger than preserving the unconditional one. -/
theorem Results.stays_fair {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω] {μ : Measure Ω} {R : Ω → S} {X : Ω → ℕ → Bool} {K : Strategy S} (hR : Measurable R) (hX : Measurable X) (hK : ∀ i,Measurable (K i))
    (h : Fair μ R X) : Fair μ R (fun ω => output K (R ω) (X ω)) :=
  SparseSurgery.stays_fair hR hX hK h

/-- Equal fair prefix laws give equal laws on the full product σ-algebra. -/
theorem Results.same_product {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω] {μ : Measure Ω} {R : Ω → S} {X : Ω → ℕ → Bool} [IsFiniteMeasure μ] {Y : Ω → ℕ → Bool}
    (hX : Measurable X) (hY : Measurable Y) (hx : Fair μ R X) (hy : Fair μ R Y) :
    μ.map X = μ.map Y :=
  SparseSurgery.same_product hX hY hx hy

/-- Proposition 10.1 including infinite predictable changes. -/
theorem Results.predictable {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω] {μ : Measure Ω} {R : Ω → S} {X : Ω → ℕ → Bool} {K : Strategy S} [IsFiniteMeasure μ] (hR : Measurable R) (hX : Measurable X)
    (hK : ∀ i,Measurable (K i)) (h : Fair μ R X) :
    μ.map (fun ω => output K (R ω) (X ω)) = μ.map X :=
  SparseSurgery.predictable hR hX hK h

end
end SparseSurgery
end
