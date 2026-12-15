module

public import SparseSurgery.BasisData
public import SparseSurgery.Mask

/-! # Uniform error of periodic approximation for a finite set of shifts -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {f g : ℕ → ℤ} {E : Finset ℕ} {δ : ℝ}

theorem multiples (P : Finset ℕ) (r N : ℕ) :
    (#(P.biUnion (fun p => (range N).filter fun n => p^r ∣ n+1)):ℝ) ≤
      N*(∑ p ∈ P,1/(p:ℝ)^r) := by
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [Nat.card_multiples,← mul_div_assoc,mul_one,← Nat.cast_pow]
  exact Nat.cast_div_le

/-- The error is paid at each actual multiple. There is no infinite sum of boundary errors. -/
theorem mismatch_bound (hf : Signs f) (hg : Signs g)
    (hc : ∀ p ∈ E, p.Prime ∧ f p≠g p)
    (ht : ∀ P : Finset ℕ, Disjoint P E → price f g P ≤ δ) (r N : ℕ) :
    (#(mismatches f g E r N):ℝ) ≤ N*(δ + (#E:ℝ)/(2:ℝ)^r) := by
  let Q := N.primesLE \ E
  let P := Q.filter (fun p => p.Prime ∧ f p≠g p)
  let B (F : Finset ℕ) (k : ℕ) := F.biUnion fun p => (range N).filter fun n => p^k∣n+1
  have hs : mismatches f g E r N ⊆ B P 1 ∪ B E r := by
    intro n h
    obtain ⟨hn,hd⟩ := mem_filter.mp h
    by_contra hh
    apply hd
    refine mask_cancel hf hg (by omega) hc ?_ ?_
    · intro p hp hv
      exact hh (mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hn,hv⟩⟩))
    intro p hp hv hfg
    by_contra hn'
    have hle := Nat.le_of_dvd (Nat.succ_pos n) hv
    have hP : p ∈ P := mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hle.trans (mem_range.mp hn),hp⟩,hn'⟩,hp,hfg⟩
    exact hh (mem_union_left _ (mem_biUnion.mpr
      ⟨p,hP,mem_filter.mpr ⟨hn,by simpa using hv⟩⟩))
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _)))
  rw [Nat.cast_add,mul_add]
  apply add_le_add
  · apply (multiples P 1 N).trans
    simp only [pow_one]
    exact mul_le_mul_of_nonneg_left (ht Q sdiff_disjoint) (by positivity)
  apply (multiples E r N).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he (p : ℕ) (hp : p∈E) : 1/(p:ℝ)^r ≤ 1/(2:ℝ)^r :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (hc p hp).1.two_le) _)
  exact (sum_le_sum he).trans (by simp [div_eq_mul_inv])

theorem small_mismatch (hf : Signs f) (hg : Signs g) {M : ℝ} (hm : Budget f g M)
    (hd : 0<δ) :
    ∃ E : Finset ℕ, (∀ p ∈ E, Nat.Prime p) ∧ ∃ r : ℕ, ∀ N : ℕ,
      (#(mismatches f g E r N):ℝ) ≤ N*δ := by
  obtain ⟨E,hE,ht⟩ := frontier hm (show 0<δ/2 by positivity)
  obtain ⟨r,hr⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually_ge_atTop
    ((#E:ℝ)/(δ/2))).exists
  refine ⟨E,fun p hp => (hE p hp).1,r,fun N => (mismatch_bound hf hg hE ht r N).trans ?_⟩
  rw [div_le_iff₀ (by positivity)] at hr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith

/-- At most one discarded start per offset and failed site. -/
theorem approximate_words (hf : Signs f) (hg : Signs g) (E A : Finset ℕ) (r N B : ℕ)
    (hb : ∀ a ∈ A, a≤B) :
    |(∑ n ∈ range N,obs g A n) - ∑ n ∈ range N,wordMask E A r n*obs f A n| ≤
    2 * (#A:ℝ) * #(mismatches f g E r (N+B)) := by
  let D := mismatches f g E r (N+B)
  let W := A.biUnion fun a => D.image fun n => n-a
  let S := (range N).filter fun n => obs g A n ≠ wordMask E A r n*obs f A n
  have hs : S ⊆ W := by
    intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    by_contra hh
    apply hd
    rw [wordMask,obs,obs,← prod_mul_distrib]
    refine prod_congr rfl fun a ha => ?_
    rw [show n+1+a=n+a+1 by omega]
    by_contra he
    have hm : n+a∈D := mem_filter.mpr ⟨mem_range.mpr (by
      have := hb a ha;have := mem_range.mp hn;omega),he⟩
    exact hh (mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨n+a,hm,Nat.add_sub_cancel n a⟩⟩)
  have hc : #S ≤ #A*#D := by
    apply (card_le_card hs).trans
    exact card_biUnion_le.trans ((sum_le_sum (fun a _ => card_image_le)).trans (by simp))
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ ∈ S, (2:ℝ))
  · unfold S
    rw [sum_filter]
    apply sum_le_sum
    intro n _
    split
    · exact (abs_sub _ _).trans (by rw [abs_mul,mask_unit,obs_abs hf,obs_abs hg];norm_num)
    next he => simp [not_ne_iff.mp he]
  rw [sum_const,nsmul_eq_mul]
  have hh : (#S:ℝ) ≤ #A*(#D:ℝ) := by exact_mod_cast hc
  change _ ≤ 2*(#A:ℝ)*#D
  linarith

end
end SparseSurgery
end
