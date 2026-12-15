module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Sparse prime surgery and distributed programming at the critical scale

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
-/

open Finset Real Filter MeasureTheory Chebyshev
open scoped Classical Topology ENNReal
noncomputable section
namespace SparseSurgery
@[expose] public section

/-- Chebyshev weight with reciprocal damping. -/
def weight (p : ℕ) := log p / p

/-- Harmonic mass of a finite set. -/
def harmonicMass (F : Finset ℕ) := ∑ n ∈ F, 1/(n:ℝ)

/-- Squarefree products of a given set of primes. -/
def rad (P : Finset ℕ) := ∏ p ∈ P,p

/-- Sites with no prime pivot above the real cutoff. -/
def bad (x Y : ℝ) := (Ioc 0 ⌊x⌋₊).filter fun n =>
  ∀ p : ℕ, p ∈ n.primeFactors → Odd (n.factorization p) → (p:ℝ) ≤ Y

/-- The squarefree kernel, represented by its primes. -/
def kernel (n : ℕ) := n.primeFactors.filter fun p => Odd (n.factorization p)

/-- Root of the square part. -/
def root (n : ℕ) := ∏ p ∈ n.primeFactors, p^(n.factorization p/2)

/-- The natural unit of the second-order correction. -/
def unitScale (L : ℝ) := √(L/(2*log L))

/-- Logarithm of the large prime threshold. -/
def height (L : ℝ) := (log L + log (log L)/2-7)*unitScale L

/-- Improved admissible length. Here L is log N. -/
def lengthAt (L : ℝ) := ⌊exp (height L - unitScale L)⌋₊

/-- Explicit domain of the finite estimates. -/
def large (L : ℝ) := 0<L ∧ 480000 ≤ log L ∧ 16 ≤ log (log L)

/-- A contaminated start can be written as a site minus an offset. -/
def rejected (D : Finset ℕ) (m : ℕ) :=
  (range m).biUnion fun j => D.image fun n => n-j

/-- At every offset the first large odd prime can be used as a pivot. -/
def available (a m : ℕ) (Y : ℝ) := ∀ j < m,
  ∃ p : ℕ, p ∈ (a+j).primeFactors ∧ Odd ((a+j).factorization p) ∧ Y < p

/-- Half of the ambient interval is used for possible starts. -/
def good (N m : ℕ) (Y : ℝ) :=
  (Icc N (N+N/2)).filter fun a => available a m Y

/-- Completely multiplicative signs on the positive integers with zero adjoined. -/
def Signs (f : ℕ → ℤ) := f 0 = 0 ∧ (∀ n, 0<n → f n = 1 ∨ f n = -1) ∧
  ∀ a b, f (a*b) = f a * f b

/-- Change a finite set of prime signs. -/
def flip (E : Finset ℕ) (f : ℕ → ℤ) (n : ℕ) := f n * ∏ p ∈ E, (-1:ℤ)^n.factorization p

/-- The mass of changed primes among those tested. -/
def price (f g : ℕ → ℤ) (P : Finset ℕ) :=
  harmonicMass (P.filter fun p => p.Prime ∧ f p ≠ g p)

/-- A finite prime budget, equivalently a uniform bound on all finite expenditures. -/
def Budget (f g : ℕ → ℤ) (r : ℝ) := ∀ P, price f g P ≤ r

/-- Observable mismatches in a target pattern. -/
def errors {ι : Type} (I : Finset ι) (x : ι → ℕ) (w : ι → ℤ) (f : ℕ → ℤ) :=
  I.filter fun i => f (x i) ≠ w i

/-- Individual contribution to the distance. -/
def charge (f g : ℕ → ℤ) (p : ℕ) : ℝ :=
  if p.Prime ∧ f p ≠ g p then 1/(p:ℝ) else 0

/-- A condition on values that can be inspected through a finite prefix. -/
def Local (A : ℕ → (ℕ → ℤ) → Prop) :=
  ∀ N f g, (∀ x ≤ 2*N, g x = f x) → A N f → A N g

/-- Cofinal opportunities to achieve a local condition while freezing any prescribed prefix. -/
def Reachable (D : Set ℕ) (A : ℕ → (ℕ → ℤ) → Prop) :=
  ∀ f, Signs f → ∀ T : ℕ, ∀ r : ℝ, 0<r → ∃ N ∈ D, T<N ∧
    ∃ g, Signs g ∧ Budget f g r ∧ (∀ x ≤ T, g x = f x) ∧ A N g

/-- The given word occurs entirely inside the dyadic window. -/
def occurs (m : ℕ → ℕ) (w : ℕ → ℕ → ℤ) (N : ℕ) (f : ℕ → ℤ) :=
  ∃ a : ℕ, N ≤ a ∧ a+m N ≤ 2*N+1 ∧ ∀ j < m N, f (a+j) = w N j

/-- Walsh observation with zero-based indexing of the origin. -/
def obs (f : ℕ → ℤ) (A : Finset ℕ) (n : ℕ) := ∏ a ∈ A, (f (n+1+a):ℝ)

/-- Vanishing ordinary average. -/
def Vanishes (u : ℕ → ℝ) := ∀ ε : ℝ, 0<ε →
  ∀ᶠ N : ℕ in atTop, |∑ n ∈ range N,u n| ≤ ε*N

/-- The correlation formulation of normality in the article. -/
def Normal (f : ℕ → ℤ) := ∀ A : Finset ℕ, A.Nonempty → Vanishes (obs f A)

/-- Shift all tests together. -/
def slide (A : Finset ℕ) (t : ℕ) := A.image (t+·)

/-- Capping each exceptional valuation yields an exactly periodic mask on positive sites. -/
def mask (E : Finset ℕ) (r n : ℕ) := ∏ p ∈ E, (-1:ℝ)^min r (n.factorization p)

/-- Mask for the product of letters in a word. -/
def wordMask (E A : Finset ℕ) (r n : ℕ) := ∏ a ∈ A, mask E r (n+1+a)

/-- Zero-based sites at which the periodic proxy fails. -/
def mismatches (f g : ℕ → ℤ) (E : Finset ℕ) (r N : ℕ) :=
  (range N).filter fun n => (g (n+1):ℝ) ≠ mask E r (n+1)*f (n+1)

/-- The original scale with its integer part. -/
def published (N : ℕ) := ⌊exp (√(log N * log (log N)/2))⌋₊

/-- Site exclusion set due to already reserved prime coordinates. -/
def blocked (F : Finset ℕ) (b D : ℕ) :=
  F.biUnion fun p => (Ico b (b+D)).filter fun n => p∣n

/-- Number of starts charged to bad sites in the full region and to reserved prime multiples. -/
def loss (N D m k : ℕ) (Y : ℝ) :=
  m * (#(bad (2*(N:ℝ)) Y):ℝ) + (m:ℝ)*k*(D/Y+1)

/-- The output agrees with the input on all unlisted prime signs. -/
def Supported (f g : ℕ → ℤ) (E : Finset ℕ) := ∀ p : ℕ, p.Prime → p ∉ E → g p = f p

/-- The witness avoids every reserved divisor. -/
def Witness (F : Finset ℕ) (b D m : ℕ) (w g : ℕ → ℤ) :=
  ∃ a : ℕ, b ≤ a ∧ a+m ≤ b+D ∧ (∀ j<m, g (a+j)=w j) ∧
    ∀ p∈F, ∀ j<m, ¬p∣a+j

/-- Prime charge with an arbitrary positive exponent. -/
def fee (σ : ℝ) (f g : ℕ → ℤ) (p : ℕ) : ℝ :=
  if p.Prime ∧ f p ≠ g p then (p:ℝ)^(-σ) else 0

/-- Finite test version of the weighted distance bound. -/
def Cap (σ : ℝ) (f g : ℕ → ℤ) (r : ℝ) := ∀ P : Finset ℕ, (∑ p ∈ P,fee σ f g p) ≤ r

/-- A single step costs arbitrarily little in a specified power metric.
The support of each step is finite. -/
def Cheap (A : ℕ → (ℕ → ℤ) → Prop) (σ : ℝ) :=
  ∀ f, Signs f → ∀ T : ℕ, ∀ r : ℝ, 0<r → ∃ N, T<N ∧
    ∃ g, Signs g ∧ (∃ E, Supported f g E) ∧ Cap σ f g r ∧
      (∀ x ≤ T, g x = f x) ∧ A N g

/-- The left guard and the first ℓ letters all lie in the observation window. -/
def beginnings (g : ℕ → ℤ) (x H ℓ : ℕ) :=
  (Icc (x+1) (x+H-ℓ)).filter fun n =>
    g (n-1) ≠ g n ∧ ∀ j < ℓ, g (n+j) = g n

/-- An origin-wise lower bound, hence independent of the origin law. -/
def Intense (H ℓ q : ℕ → ℕ) (N : ℕ) (g : ℕ → ℤ) :=
  0<ℓ N ∧ ∀ x : ℕ, N ≤ x → x+H N ≤ 2*N+1 → q N ≤ #(beginnings g x (H N) (ℓ N))

/-- A guard, followed by positive runs separated by negative guards. -/
def burst (ℓ j : ℕ) : ℤ := if j%(ℓ+1)=0 then -1 else 1

/-- Number of sites including the last guard. -/
def sites (ℓ q : ℕ) := 1+q*(ℓ+1)

/-- Permissible number of cells at the stated scale. Parameter c equals the square root of σ. -/
def capacity (L c : ℝ) := exp (c*height L - 2*unitScale L)

/-- Raise the prime threshold when the power metric is more demanding. -/
def cutoff (L c : ℝ) := exp (height L/c)

/-- Size allowed for one guarded insert. -/
def room (L : ℝ) := exp (unitScale L/4)

/-- The integer logarithm of the target window size, using natural logarithms. -/
def order (L a : ℝ) := ⌊(L-a)/log 2⌋₊

/-- The corresponding window size is exactly a power of two. -/
def window (L a : ℝ) := 2^order L a

/-- A site count much larger than every power of the logarithm. -/
def quota (L : ℝ) := ⌊exp (unitScale L/8)⌋₊

/-- The deficit a(L) fits the finite estimates at exponent σ = c². -/
def Fits (a : ℝ → ℝ) (c : ℝ) :=
  ∀ᶠ L : ℝ in atTop, 0≤a L ∧ a L+4 ≤ c*height L-2*unitScale L

/-- The finite test records all rounding and non-vacuity requirements. -/
def Program (a : ℝ → ℝ) (N : ℕ) (g : ℕ → ℤ) :=
  (∃ j : ℕ,N=2^j) ∧ large (log N) ∧ window (log N) (a (log N))≤N ∧
  Intense (fun n => window (log n) (a (log n)))
    (fun n => order (log n) (a (log n))) (fun n => quota (log n)) N g

/-- Integer origins of windows contained in the dyadic region. -/
def origins (N H : ℕ) := Icc N (2*N+1-H)

/-- Probability of a count event under the uniform origin law. -/
def observed (P : Finset ℕ) (z : ℕ → ℕ) (A : Set ℕ) :=
  (#(P.filter fun x => z x ∈ A):ℝ) / #P

/-- The actual mean, retaining every origin. -/
def mean (P : Finset ℕ) (z : ℕ → ℕ) := (∑ x ∈ P, (z x:ℝ)) / #P

/-- Poisson law of unit mean. -/
def atom (k : ℕ) : ℝ := exp (-1)/k.factorial

/-- Poisson probability of a set. -/
def poisson (A : Set ℕ) := ∑' k : ℕ, if k∈A then atom k else 0

/-- Total variation as a supremum over all count events. -/
def tv (P : Finset ℕ) (z : ℕ → ℕ) :=
  sSup (Set.range (fun A => |observed P z A - poisson A|))

/-- A fixed function and a fixed origin window determine the count, without extra randomness. -/
def count (a : ℝ → ℝ) (g : ℕ → ℤ) (N x : ℕ) :=
  #(beginnings g x (window (log N) (a (log N))) (order (log N) (a (log N))))

/-- All integer origins including the last possible one. -/
def domain (a : ℝ → ℝ) (N : ℕ) := origins N (window (log N) (a (log N)))

/-- Both limiting assertions for the same observed moving count. -/
def Diverges (a : ℝ → ℝ) (g : ℕ → ℤ) (X : ℕ → ℕ) :=
  Tendsto (fun i => tv (domain a (X i)) (count a g (X i))) atTop (𝓝 1) ∧
  Tendsto (fun i => mean (domain a (X i)) (count a g (X i))) atTop atTop

/-- Deficit in the log of the window length in Theorem 2.6. -/
def deficit (α L : ℝ) := α*√(L*log L)

/-- A longer deficit produces a shorter observation window. -/
def edge (c L : ℝ) := c*height L - 2*unitScale L - 4

/-- Restate the original logarithmic count requirement at all eligible origins. -/
def many (a : ℝ→ℝ) (N : ℕ) (g : ℕ → ℤ) :=
  ∀ x : ℕ, N≤x → x+window (log N) (a (log N))≤2*N+1 →
    ⌊log N⌋₊ ≤ count a g N x

/-- The component at finite distance from f. -/
def family (σ : ℝ) (f : ℕ → ℤ) :=
  {g | Signs g ∧ ∃ r, Cap σ f g r}

/-- Relative sequential Cauchy property using finite test bounds. -/
def IsCauchy (σ : ℝ) (u : ℕ → ℕ → ℤ) :=
  ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ i≥K, ∀ j≥K, Cap σ (u i) (u j) ε

/-- Relative closure in the power metric. -/
def DenseIn (σ : ℝ) (f : ℕ → ℤ) (U : Set (ℕ → ℤ)) :=
  ∀ g ∈ family σ f, ∀ ε : ℝ, 0<ε → ∃ h ∈ family σ f, h ∈ U ∧ Cap σ g h ε

/-- Relative openness, using enclosed positive-radius closed balls. -/
def OpenIn (σ : ℝ) (f : ℕ → ℤ) (U : Set (ℕ → ℤ)) :=
  ∀ g ∈ family σ f, g∈U → ∃ ε : ℝ, 0<ε ∧
    ∀ h ∈ family σ f, Cap σ g h ε → h∈U

/-- A countable intersection of relatively open dense sets. -/
def Residual (σ : ℝ) (f : ℕ → ℤ) (U : Set (ℕ → ℤ)) :=
  ∃ V : ℕ → Set (ℕ → ℤ), (∀ i, OpenIn σ f (V i) ∧ DenseIn σ f (V i)) ∧
    ∀ g ∈ family σ f, g∈U ↔ ∀ i,g∈V i

/-- Finite switches of the base, a countable set of completely multiplicative signs. -/
def finiteOrbit (f : ℕ → ℤ) := Set.range (fun E : Finset ℕ => flip E f)

/-- Unboundedly many successful tests. -/
def Recurrent (A : ℕ → (ℕ → ℤ) → Prop) := {g | ∃ᶠ N : ℕ in atTop,A N g}

/-- The scale S in the paper, evaluated at L = log N. -/
def baseScale (L : ℝ) := √(L*log L)

/-- Hamming ball cardinality, with the zero convention for excessive binomial indices. -/
def volume (b k : ℕ) := ∑ j ∈ range (k+1), b.choose j

/-- Finite subsets of cardinality at most k. -/
def ball {ι : Type} (I : Finset ι) (k : ℕ) :=
  I.powerset.filter fun t => #t ≤ k

/-- A prime set acts on the block beginning at n by a sign multiplier at each offset. -/
def factor (n i : ℕ) (E : Finset ℕ) := ∏ p ∈ E, (-1:ℤ)^(n+i).factorization p

/-- Hamming support of the multiplier vector. -/
def action (n b : ℕ) (E : Finset ℕ) :=
  (range b).filter fun i => factor n i E ≠ 1

/-- All transformations possible with k changes, without a bound on the prime names. -/
def actions (n b k : ℕ) :=
  (range b).powerset.filter fun t =>
    ∃ E : Finset ℕ, (∀ p ∈ E,Nat.Prime p) ∧ #E≤k ∧ action n b E=t

/-- Recover a multiplier from letter offsets on the left and small primes on the right. -/
def decode (n b : ℕ) (S : Finset (ℕ ⊕ ℕ)) :=
  (range b).filter fun i => (if i ∈ S.toLeft then (-1:ℤ) else 1)*factor n i S.toRight ≠ 1

/-- All decodable words. Some may have no realization by primes. -/
def codes (n b k : ℕ) :=
  (ball ((range b).disjSum b.primesLE) k).image (decode n b)

/-- Strategies may inspect the seed and exactly those bits with index strictly smaller. -/
abbrev Strategy (S : Type) := (i : ℕ) → S × (Fin i → Bool) → Bool

/-- Indices 0 through n inclusive. -/
abbrev Bits (n : ℕ) := ↥(Iic n) → Bool

/-- Conventions false and true encode plus and minus signs. -/
def output {S : Type} (K : Strategy S) (s : S) (x : ℕ → Bool) (i : ℕ) :=
  xor (x i) (K i (s, fun j => x j.val))

/-- The induced prefix map. -/
def truncate {S : Type} (K : Strategy S) (s : S) (n : ℕ) (x : Bits n) (i : ↥(Iic n)) :=
  xor (x i) (K i.val (s, fun j => x ⟨j.val,mem_Iic.mpr
    (le_trans j.isLt.le (mem_Iic.mp i.property))⟩))

/-- Restriction of the prime sequence. -/
def headBits (n : ℕ) (x : ℕ → Bool) : Bits n := fun i => x i.val

/-- Uniform finite prefixes independent of every measurable seed event. -/
def Fair {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] (μ : Measure Ω)
    (R : Ω → S) (X : Ω → ℕ → Bool) := ∀ (n : ℕ) (w : Bits n) (B : Set S), MeasurableSet B →
      μ {ω | R ω ∈ B ∧ headBits n (X ω) = w} = μ (R ⁻¹' B)*((2:ℝ≥0∞)^(n+1))⁻¹

end
end SparseSurgery
end
