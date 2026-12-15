module

public import SparseSurgery.BasisData
public import SparseSurgery.Surgery

/-! # Prime distance, its tails and concatenation -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {f g k : ℕ → ℤ} {r s : ℝ}

theorem charge_nonneg (f g : ℕ → ℤ) : 0 ≤ charge f g := by
  intro p
  change (0:ℝ) ≤ _
  unfold charge
  split <;> positivity

theorem price_eq (f g : ℕ → ℤ) (P : Finset ℕ) :
    price f g P = ∑ p ∈ P, charge f g p := by
  rw [price,harmonicMass,sum_filter]
  rfl

theorem budget_refl (f : ℕ → ℤ) (hr : 0≤r) : Budget f f r := by
  intro P
  simpa [price,harmonicMass]

theorem budget_symm (h : Budget f g r) : Budget g f r := by
  intro P
  simpa [price,ne_comm] using h P

/-- A bound on all finite expenditures controls the full series. -/
theorem full_cost (h : Budget f g r) :
    Summable (charge f g) ∧ (∑' p, charge f g p) ≤ r := by
  have hc := charge_nonneg f g
  have ht (P : Finset ℕ) : (∑ p ∈ P, charge f g p) ≤ r := (price_eq f g P).symm.le.trans (h P)
  exact ⟨summable_of_sum_le hc ht,Real.tsum_le_of_sum_le hc ht⟩

theorem budget_iff (f g : ℕ → ℤ) :
    (∃ r, Budget f g r) ↔ Summable (charge f g) := by
  constructor
  · rintro ⟨_,h⟩
    exact (full_cost h).1
  intro h
  refine ⟨∑' p, charge f g p,fun P => ?_⟩
  rw [price_eq]
  exact h.sum_le_tsum _ (fun p _ => charge_nonneg f g p)

theorem frontier (h : Budget f g r) (hs : 0<s) :
    ∃ E : Finset ℕ, (∀ p ∈ E, p.Prime ∧ f p ≠ g p) ∧
      ∀ P : Finset ℕ, Disjoint P E → price f g P ≤ s := by
  have ht := (full_cost h).1.hasSum
  obtain ⟨I,hI⟩ := (ht.eventually (lt_mem_nhds (show
    (∑' p, charge f g p)-s < ∑' p,charge f g p by linarith))).exists
  let E := I.filter fun p => p.Prime ∧ f p ≠ g p
  have hh : (∑ p ∈ E, charge f g p) = ∑ p ∈ I, charge f g p := by
    rw [sum_filter]
    exact sum_congr rfl fun p _ => by unfold charge;split <;> simp_all
  refine ⟨E,fun p hp => (mem_filter.mp hp).2,fun P hd => ?_⟩
  have hu := (full_cost h).1.sum_le_tsum (P ∪ E) (fun p _ => charge_nonneg f g p)
  rw [sum_union hd,hh] at hu
  rw [price_eq]
  change (∑' p, charge f g p)-s < ∑ p ∈ I,charge f g p at hI
  linarith

theorem triangle (h : Budget f g r) (h' : Budget g k s) : Budget f k (r+s) := by
  intro P
  apply le_trans _ (add_le_add (h P) (h' P))
  simp only [price_eq,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have h₀ : (0:ℝ) ≤ 1/p := by positivity
  unfold charge
  split_ifs <;> first | linarith | grind

/-- Cost bound for an arbitrary finite change wholly above a real threshold. -/
theorem cost_above {E : Finset ℕ} {Y : ℝ} (hy : 0<Y) (hp : ∀ p : ℕ, p ∈ E → Y<p) :
    harmonicMass E ≤ (#E:ℝ) / Y := by
  apply le_trans (sum_le_sum (s:=E) (fun p h => one_div_le_one_div_of_le hy (hp p h).le))
  simp [div_eq_mul_inv]

end
end SparseSurgery
end
