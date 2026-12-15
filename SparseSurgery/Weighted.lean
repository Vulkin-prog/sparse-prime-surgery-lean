module

public import SparseSurgery.BasisData
public import SparseSurgery.Triangular

/-! # Power budgets and distributed programming -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {f g h : ℕ → ℤ} {r s σ Y : ℝ} {N D m k : ℕ}

theorem fee_nonneg (σ : ℝ) (f g : ℕ → ℤ) : 0 ≤ fee σ f g := by
  intro p
  change (0:ℝ) ≤ _
  unfold fee
  split <;> positivity

theorem cap_zero (f : ℕ → ℤ) (σ : ℝ) (hr : 0≤r) : Cap σ f f r := by
  intro P
  simpa [fee]

theorem cap_add (h₁ : Cap σ f g r) (h₂ : Cap σ g h s) : Cap σ f h (r+s) := by
  intro P
  apply le_trans _ (add_le_add (h₁ P) (h₂ P))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have h₀ : (0:ℝ) ≤ (p:ℝ)^(-σ) := by positivity
  unfold fee
  split_ifs <;> first | linarith | grind

theorem cap_sum (hc : Cap σ f g r) :
    Summable (fee σ f g) ∧ (∑' p,fee σ f g p) ≤ r :=
  ⟨summable_of_sum_le (fee_nonneg σ f g) hc, Real.tsum_le_of_sum_le (fee_nonneg σ f g) hc⟩

theorem cap_budget (hs : σ ≤ 1) (hc : Cap σ f g r) : Budget f g r := by
  intro P
  rw [price_eq]
  apply le_trans _ (hc P)
  apply sum_le_sum
  intro p hp
  unfold fee charge
  split
  next h =>
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h.1.one_le) (by linarith)
  exact le_rfl

theorem supported_cap {E : Finset ℕ} (h : Supported f g E) (hs : 0≤σ)
    (hy : 0<Y) (he : ∀ p : ℕ, p∈E → Y<p) (hk : #E≤k) :
    Cap σ f g (k*Y^(-σ)) := by
  intro P
  have hp (p) (h' : p∈P) (ht : p ∉ E) : fee σ f g p=0 := by
    unfold fee
    split
    next hc => exact False.elim (hc.2 (h p hc.1 ht).symm)
    rfl
  have hx : (∑ p ∈ P,fee σ f g p) = ∑ p ∈ P∩E,fee σ f g p := by
    symm
    exact sum_subset inter_subset_left fun p h' he => hp p h' fun hq => he (mem_inter.mpr ⟨h',hq⟩)
  rw [hx]
  have hh (p) (ht : p∈P∩E) : fee σ f g p ≤ Y^(-σ) := by
    unfold fee
    split
    · exact Real.rpow_le_rpow_of_nonpos hy (he p (mem_inter.mp ht).2).le (by linarith)
    positivity
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card inter_subset_right).trans hk)) (by positivity)

theorem supported_small {E : Finset ℕ} (hf : Signs f) (hg : Signs g) (h : Supported f g E)
    (he : ∀ p : ℕ, p∈E → Y<p) {n : ℕ} (hn : (n:ℝ)≤Y) : g n=f n := by
  by_cases hz : n=0
  · simp [hz,hg.1,hf.1]
  apply agree hg hf
  intro p hp hd
  exact h p hp fun ht => (he p ht).not_ge
    ((Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd)).trans hn)

/-- Strengthened Lemma 2.5. A power budget for every fixed nonnegative exponent. -/
theorem distributed {ι : Type} (hf : Signs f) (I : Finset ι) (x : ι→ℕ) (w : ι→ℕ→ℤ)
    (hcell : ∀ i ∈ I, 0<x i ∧ x i+D≤2*N+1)
    (hw : ∀ i ∈ I, ∀ j<m, w i j=1 ∨ w i j= -1)
    (hm : m ≤ D) (hy : m<Y)
    (hl : loss N D m ((#I-1)*m) Y < (D:ℝ)-m+1) :
    ∃ g E, Signs g ∧ Supported f g E ∧ (∀ p∈E, p.Prime ∧ Y<p) ∧ #E ≤ #I*m ∧
      (∀ i ∈ I, Witness ∅ (x i) D m (w i) g) ∧
      (∀ n : ℕ, (n:ℝ)≤Y → g n=f n) ∧
      ∀ σ : ℝ, 0≤σ → Cap σ f g (((#I*m:ℕ):ℝ)*Y^(-σ)) := by
  have hk : #(∅ : Finset ℕ)+#I*m ≤ (#I-1)*m+m := by
    have h := Nat.mul_le_mul_right m (show #I ≤ (#I-1)+1 by omega)
    simpa [add_mul] using h
  obtain ⟨g,E,hg,hs,hE,hc,hw⟩ := triangular hf I x w hcell hw hm hy hl (by simp) hk
  have he := fun p h => (hE p h).2
  exact ⟨g,E,hg,hs,hE,hc,hw,fun _ hn => supported_small hf hg hs he hn,
    fun _ hσ => supported_cap hs hσ (lt_of_le_of_lt (Nat.cast_nonneg _) hy) he hc⟩

end
end SparseSurgery
end
