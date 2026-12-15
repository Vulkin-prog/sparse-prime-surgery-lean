module

public import SparseSurgery.Compression

/-! # Heavy transformations and binomial volume ratios -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
@[expose] public section


variable {b k j : ℕ}

/-- Every ordinary Hamming mask has a code, even if private primes are unavailable. -/
theorem masks (n b k : ℕ) : ball (range b) k ⊆ codes n b k := by
  intro T h
  obtain ⟨hh,ht⟩ := mem_filter.mp h
  have hs := mem_powerset.mp hh
  refine mem_image.mpr ⟨T.disjSum ∅,mem_filter.mpr ⟨mem_powerset.mpr
    (disjSum_mono hs (empty_subset _)),by simpa using ht⟩,?_⟩
  ext i
  simp only [decode,toLeft_disjSum,toRight_disjSum]
  by_cases h : i∈T
  · simp [factor,h,hs h]
  simp [factor,h]

/-- Collective-column estimate of Lemma 8.4. -/
theorem heavy (n b k : ℕ) :
    #((actions n b k).filter fun t => k < #t) ≤ volume (b+#b.primesLE) k-volume b k := by
  have hs : ((actions n b k).filter fun t => k < #t) ⊆ codes n b k \ ball (range b) k := by
    intro t h
    obtain ⟨h,ht⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨compression _ _ _ h,fun hb => ht.not_ge (mem_filter.mp hb).2⟩
  apply (card_le_card hs).trans
  rw [card_sdiff_of_subset (masks n b k),ball_card,card_range]
  exact Nat.sub_le_sub_right (code_count n b k) _

theorem volume_pos (b k : ℕ) : 0 < volume b k :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,by simp,by simp⟩

/-- Every term in the binomial sum pays only for its own index. -/
theorem choose_ratio (hk : k≤b) (hj : j≤k) (d : ℕ) :
    ((b+d).choose j:ℝ) ≤ (b.choose j:ℝ)*(1+(d:ℝ)/((b-k:ℕ)+1))^j := by
  let x := (d:ℝ)/((b-k:ℕ)+1)
  have hx : 0≤x := by unfold x;positivity
  have hd : (((b-k:ℕ):ℝ)+1)*x=d := mul_div_cancel₀ _ (by positivity)
  induction j with
  | zero => simp
  | succ i ih =>
    have hp : (0:ℝ)<↑(i+1:ℕ) := by positivity
    have ha : b+d-i=b-i+d := by omega
    have hv : (((b-k:ℕ):ℝ)+1) ≤ ((b-i:ℕ):ℝ) := by exact_mod_cast (show b-k+1 ≤ b-i by omega)
    have hw : ((b+d-i:ℕ):ℝ) ≤ ((b-i:ℕ):ℝ)*(1+x) := by
      rw [ha,Nat.cast_add]
      linarith [mul_le_mul_of_nonneg_right hv hx]
    apply le_of_mul_le_mul_right _ hp
    rw [← Nat.cast_mul,Nat.choose_succ_right_eq,Nat.cast_mul]
    apply le_trans (mul_le_mul (ih (by omega)) hw (by positivity)
      (by change 0≤(b.choose i:ℝ)*(1+x)^i;positivity))
    rw [mul_right_comm (↑(b.choose (i+1)):ℝ),← Nat.cast_mul,Nat.choose_succ_right_eq,Nat.cast_mul]
    change _ ≤ _ * (1+x)^(i+1)
    rw [pow_succ]
    unfold x
    exact le_of_eq (by ring)

/-- Full two-step ratio estimate, including k = 0 and k = b. -/
theorem volume_ratio (hk : k≤b) (d : ℕ) :
    (volume (b+d) k:ℝ)/volume b k ≤ (1+(d:ℝ)/((b-k:ℕ)+1))^k ∧
    (1+(d:ℝ)/((b-k:ℕ)+1))^k ≤ exp ((k:ℝ)*d/((b-k:ℕ)+1)) := by
  constructor
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (volume_pos b k)),mul_comm,volume,volume,
      Nat.cast_sum,Nat.cast_sum,sum_mul]
    apply sum_le_sum
    intro j hj
    have ht := Nat.le_of_lt_succ (mem_range.mp hj)
    apply (choose_ratio hk ht d).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (le_add_of_nonneg_right (by positivity)) ht) (by positivity)
  rw [mul_div_assoc,exp_natCast_mul]
  apply pow_le_pow_left₀ (by positivity)
  linarith [add_one_le_exp ((d:ℝ)/((b-k:ℕ)+1))]

end
end SparseSurgery
end
