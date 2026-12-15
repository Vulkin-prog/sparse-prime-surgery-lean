module

public import SparseSurgery.BasisData
public import SparseSurgery.Stability

/-! # Avoiding a reserved set in one cell -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {b D N m p k : ℕ} {Y : ℝ} {F : Finset ℕ}

theorem in_cell (_hp : 0<p) (b D : ℕ) :
    (#((Ico b (b+D)).filter fun n => p∣n):ℝ) ≤ (D:ℝ)/p+1 := by
  let W := (Ico b (b+D)).filter fun n => p∣n
  have hc : #W ≤ D/p+1 := by
    by_cases hW : W.Nonempty
    · let a := W.min' hW
      obtain ⟨ha,hd⟩ := mem_filter.mp (show a ∈ W from min'_mem _ _)
      have hl := (mem_Ico.mp ha).1
      have ht : #W ≤ #(range (D/p+1)) := by
        apply card_le_card_of_injOn (fun n => (n-a)/p)
        · intro n h
          have hu := (mem_Ico.mp (mem_filter.mp (show n∈W from h)).1).2
          exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
        intro n h l h' he
        have hn : a≤n := min'_le W _ h
        have hm : a≤l := min'_le W _ h'
        have ht : n-a=l-a :=
          (Nat.mul_div_cancel' (Nat.dvd_sub (mem_filter.mp h).2 hd)).symm.trans
          ((congrArg (p*·) he).trans (Nat.mul_div_cancel' (Nat.dvd_sub (mem_filter.mp h').2 hd)))
        omega
      simpa only [card_range] using ht
    simp [not_nonempty_iff_eq_empty.mp hW]

  apply (Nat.cast_le.mpr hc).trans
  push_cast
  exact add_le_add_left Nat.cast_div_le _

theorem blocked_le (b D : ℕ) (hy : 0<Y) (hf : ∀ p : ℕ, p∈F → Y<p) :
    (#(blocked F b D):ℝ) ≤ #F*((D:ℝ)/Y+1) := by
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  apply le_trans (b:=∑ _ ∈ F, ((D:ℝ)/Y+1))
  · apply sum_le_sum
    intro p hp
    refine (in_cell (Nat.cast_pos.mp (hy.trans (hf p hp))) _ _).trans ?_
    gcongr
    exact (hf p hp).le
  simp [mul_add]

/-- A block can be placed in any cell once the local exclusions fit. -/
theorem place (hb : 0<b) (hu : b+D≤2*N+1) (hm : m≤D) (hy : 0<Y)
    (hf : ∀ p : ℕ, p∈F → Y<p) (hl : loss N D m (#F) Y < (D:ℝ)-m+1) :
    ∃ a : ℕ, b≤a ∧ a+m≤b+D ∧ available a m Y ∧
      ∀ p∈F, ∀ j<m, ¬p∣a+j := by
  let W := bad (2*(N:ℝ)) Y ∪ blocked F b D
  have hx : #(rejected W m) < #(Icc b (b+D-m)) := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    have he : #(Icc b (b+D-m)) = D-m+1 := by rw [Nat.card_Icc];omega
    rw [he,Nat.cast_add,Nat.cast_sub hm,Nat.cast_one]
    apply lt_of_le_of_lt _ hl
    apply (Nat.cast_le.mpr (rejected_le W m)).trans
    rw [Nat.cast_mul]
    have ht : (#W:ℝ) ≤ #(bad (2*(N:ℝ)) Y)+(#F:ℝ)*(D/Y+1) := by
      apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
      rw [Nat.cast_add]
      exact add_le_add le_rfl (blocked_le b D hy hf)
    unfold loss
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) m)]
  obtain ⟨a,ha,hc⟩ := exists_mem_notMem_of_card_lt_card hx
  obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
  have he (j : ℕ) (hj : j<m) : a+j∉W :=
    fun hw => hc (mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image.mpr
      ⟨a+j,hw,Nat.add_sub_cancel a j⟩⟩)
  refine ⟨a,ha,by omega,?_,?_⟩
  · intro j hj
    by_contra! hh
    apply he j hj
    exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,
      Nat.le_floor (by exact_mod_cast (show a+j ≤ 2*N by omega))⟩,hh⟩)
  intro p hp j hj hd
  apply he j hj
  exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_Ico.mpr
    ⟨by omega,by omega⟩,hd⟩⟩)

end
end SparseSurgery
end
