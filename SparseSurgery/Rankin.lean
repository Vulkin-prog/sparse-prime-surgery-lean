module

public import SparseSurgery.BasisData
public import SparseSurgery.Euler

/-! # Squarefree kernels and the finite Rankin bound -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


theorem square_part (n : ℕ) (hn : n ≠ 0) : n = rad (kernel n) * root n ^ 2 := by
  unfold rad kernel root
  rw [prod_filter,← prod_pow,← prod_mul_distrib]
  apply (Nat.prod_primeFactors_pow_factorization hn).trans
  apply prod_congr rfl
  intro p hp
  rw [← pow_mul]
  split
  next h =>
    rw [Nat.odd_iff] at h
    rw [← pow_succ']
    congr 1;omega
  next h =>
    rw [Nat.odd_iff] at h
    rw [one_mul]
    congr 1;omega

variable {x Y η : ℝ} {F : Finset ℕ}

theorem root_cover (x Y : ℝ) :
    bad x Y ⊆ ⌊Y⌋₊.primesLE.powerset.biUnion (fun F =>
      (Ioc (0:ℕ) ⌊√(x/(rad F:ℝ))⌋₊).image fun a => rad F * a^2) := by
  intro n h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  have hn := (mem_Ioc.mp h₁).1
  have hx : (n:ℝ) ≤ x := (Nat.le_floor_iff' hn.ne').mp (mem_Ioc.mp h₁).2
  have hr := square_part n hn.ne'
  have hz : 0<root n := Nat.pos_of_ne_zero fun h => by simp [h] at hr;omega
  have hp : 0<rad (kernel n) := rad_pos fun p hp =>
    (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
  refine mem_biUnion.mpr ⟨kernel n,mem_powerset.mpr ?_,mem_image.mpr
    ⟨root n,mem_Ioc.mpr ⟨hz,Nat.le_floor ?_⟩,hr.symm⟩⟩
  · intro p h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (h₂ p h h'),(Nat.mem_primeFactors.mp h).1⟩
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (Nat.cast_pos.mpr hp),mul_comm]
  exact le_trans (le_of_eq (by exact_mod_cast hr.symm)) hx

theorem rad_rpow (hp : ∀ p ∈ F, Nat.Prime p) (s : ℝ) :
    (rad F:ℝ)^s = ∏ p ∈ F, (p:ℝ)^s := by
  induction F using Finset.induction_on with
  | empty => simp [rad]
  | @insert p F h ih =>
    rw [show rad (insert p F)=p*rad F by exact prod_insert h,Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity),prod_insert h,
      ih (fun q hq => hp q (mem_insert_of_mem hq))]

theorem root_count (hx : 0 ≤ x) (he : η ≤ 1/2)
    (hp : ∀ p ∈ F, Nat.Prime p) :
    (⌊√(x/(rad F:ℝ))⌋₊:ℝ) ≤ x^(1-η)*(∏ p ∈ F, (p:ℝ)^(η-1)) := by
  rw [← rad_rpow hp,show η-1=-(1-η) by ring,Real.rpow_neg (Nat.cast_nonneg _),
    ← div_eq_mul_inv,← Real.div_rpow hx (Nat.cast_nonneg _)]
  by_cases ht : 1 ≤ x/(rad F:ℝ)
  · apply le_trans (Nat.floor_le (sqrt_nonneg _))
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le ht (by linarith)
  · rw [Nat.floor_eq_zero.mpr ((sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr (by simpa using not_le.mp ht))]
    simp only [Nat.cast_zero]
    positivity

/-- The finite bound in Lemma 2.2, including the endpoint η = 1/2. -/
theorem rankin (hx : 0 ≤ x) (he : η ≤ 1/2) (Y : ℝ) :
    (#(bad x Y):ℝ) ≤ x^(1-η)*(∏ p ∈ ⌊Y⌋₊.primesLE, (1+(p:ℝ)^(η-1))) := by
  apply le_trans (Nat.cast_le.mpr ((card_le_card (root_cover x Y)).trans card_biUnion_le))
  rw [Nat.cast_sum,prod_one_add,mul_sum]
  apply sum_le_sum
  intro F hF
  apply le_trans (Nat.cast_le.mpr card_image_le)
  rw [Nat.card_Ioc,Nat.sub_zero]
  exact root_count hx he fun p hp => (Nat.mem_primesLE.mp (mem_powerset.mp hF hp)).2

end
end SparseSurgery
end
