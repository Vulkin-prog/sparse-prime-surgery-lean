module

public import SparseSurgery.BasisData
public import SparseSurgery.Orthogonal

/-! # Agreement off multiples and capped valuation masks -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {f g : ℕ → ℤ} {n p r : ℕ} {E : Finset ℕ}

theorem one_sign (hf : Signs f) : f 1=1 := by
  have h := hf.2.2 1 1
  rcases hf.2.1 1 one_pos with h'|h' <;> simp [h'] at h ⊢

theorem agree (hf : Signs f) (hg : Signs g) (n : ℕ)
    (h : ∀ p : ℕ, Nat.Prime p → p∣n → f p=g p) : f n=g n := by
  induction n using Nat.recOnMul with
  | zero => exact hf.1.trans hg.1.symm
  | one => exact (one_sign hf).trans (one_sign hg).symm
  | prime p hp => exact h p hp dvd_rfl
  | mul a b ha hb =>
    rw [hf.2.2,hg.2.2,ha (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _)),
      hb (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))]

theorem flip_prime (hp : Nat.Prime p) (f : ℕ → ℤ) (E : Finset ℕ) :
    flip E f p = if p∈E then -f p else f p := by
  unfold flip
  split
  next h =>
    rw [prod_eq_single_of_mem p h,hp.factorization_self]
    · simp
    intro q _ hne
    simp [hp.factorization,hne]
  next h =>
    rw [prod_eq_one,mul_one]
    exact fun q hq => by
      have hne : q≠p := by rintro rfl;contradiction
      simp [hp.factorization,hne]

theorem capped (hp : Nat.Prime p) (hn : 0<n) (m : ℕ) (hd : p^r∣m) :
    min r ((n+m).factorization p) = min r (n.factorization p) := by
  apply le_antisymm
  · apply le_min (min_le_left _ _)
    rw [← hp.pow_dvd_iff_le_factorization hn.ne']
    have ht := dvd_trans (Nat.pow_dvd_pow p (min_le_left r ((n+m).factorization p))) hd
    exact (Nat.dvd_add_left ht).mp ((hp.pow_dvd_iff_le_factorization
      (by omega : n+m ≠ 0)).mpr (min_le_right _ _))
  · apply le_min (min_le_left _ _)
    rw [← hp.pow_dvd_iff_le_factorization (by omega : n+m≠0)]
    have ht := dvd_trans (Nat.pow_dvd_pow p (min_le_left r (n.factorization p))) hd
    exact (Nat.dvd_add_left ht).mpr ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (min_le_right _ _))

theorem mask_periodic (hp : ∀ p ∈ E,Nat.Prime p) (r : ℕ) (A : Finset ℕ) (n i : ℕ) :
    wordMask E A r (n+i*(∏ p ∈ E,p^r)) = wordMask E A r n := by
  apply prod_congr rfl
  intro a _
  apply prod_congr rfl
  intro p h
  rw [show n+i*(∏ q ∈ E,q^r)+1+a = n+1+a+i*(∏ q ∈ E,q^r) by omega,
    capped (hp p h) (by omega : 0<n+1+a) _ (dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun q => q^r) h) i)]

theorem mask_cancel (hf : Signs f) (hg : Signs g) (hn : 0<n)
    (hc : ∀ p ∈ E, p.Prime ∧ f p≠g p) (hv : ∀ p ∈ E, ¬p^r∣n)
    (ht : ∀ p : ℕ, Nat.Prime p → p∣n → f p≠g p → p∈E) :
    (g n:ℝ) = mask E r n * f n := by
  have he : g n=flip E f n := by
    apply agree hg (flip_signs hf E)
    intro p hp hd
    rw [flip_prime hp]
    by_cases h : p∈E
    · rw [ite_eq_left h]
      have hn := (hc p h).2
      rcases hf.2.1 p hp.pos with h|h <;> rcases hg.2.1 p hp.pos with h'|h' <;> omega
    rw [ite_eq_right h]
    exact (not_ne_iff.mp (mt (ht p hp hd) h)).symm
  rw [he,flip,Int.cast_mul,Int.cast_prod,mul_comm,mask]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hh := mt (((hc p hp).1.pow_dvd_iff_le_factorization hn.ne').mpr) (hv p hp)
  rw [min_eq_right (le_of_not_ge hh)]
  push_cast
  rfl

theorem mask_unit (E A : Finset ℕ) (r n : ℕ) : |wordMask E A r n|=1 := by
  simp [wordMask,mask,Finset.abs_prod]

end
end SparseSurgery
end
