module

public import SparseSurgery.BasisData
public import SparseSurgery.Endpoint

/-! # Most starts work at the longer scale -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {N m a p i j : ℕ} {Y : ℝ}

theorem rejected_le (D : Finset ℕ) (m : ℕ) :
    #(rejected D m) ≤ m * #D := by
  apply card_biUnion_le.trans
  exact le_trans (sum_le_sum (fun j _ => card_image_le)) (by simp)

theorem available_of_clean (_hn : 0<N) (hm : 2*m ≤ N) (ha : a ∈ Icc N (N+N/2))
    (hc : a ∉ rejected (bad (2*(N:ℝ)) Y) m) : available a m Y := by
  intro j hj
  by_contra! h
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  apply hc
  refine mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image.mpr ⟨a+j,?_,Nat.add_sub_cancel a j⟩⟩
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,Nat.le_floor ?_⟩,h⟩
  exact_mod_cast (show a+j ≤ 2*N by omega)

/-- Every excluded start is charged to a deficient integer and an offset. -/
theorem count_starts (hn : 0<N) (hm : 2*m ≤ N) (Y : ℝ) :
    N/2+1 ≤ #(good N m Y)+m * #(bad (2*(N:ℝ)) Y) := by
  let D := bad (2*(N:ℝ)) Y
  have hs : Icc N (N+N/2) ⊆ good N m Y ∪ rejected D m := by
    intro a ha
    by_cases hc : a ∈ rejected D m
    · exact mem_union_right _ hc
    exact mem_union_left _ (mem_filter.mpr ⟨ha,available_of_clean hn hm ha hc⟩)
  have ht := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (rejected_le D m) _))
  rw [Nat.card_Icc] at ht
  unfold D at ht
  omega

/-- A quarter of N starts suffice even at the improved scale. -/
theorem many_starts (h : large (log N)) :
    N < 4*#(good N (lengthAt (log N)) (exp (height (log N)))) := by
  have hn : 0<N := Nat.pos_of_ne_zero fun he => by simp [he,large] at h
  have he : exp (log N) = N := exp_log (Nat.cast_pos.mpr hn)
  obtain ⟨_,hm,_⟩ := length_bound h
  rw [he] at hm
  have ht := count_starts hn (show 2*lengthAt (log N) ≤ N by exact_mod_cast hm) (exp (height (log N)))
  have hu := (height_bounds h).2.2.1
  have hv : 4*exp (-unitScale (log N)/4) < 1 := by
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith [Real.add_one_le_exp (unitScale (log N)/4)]
  have hx := scarce h
  rw [he] at hx
  have hy : 4 * ((lengthAt (log N):ℝ)*(#(bad (2*(N:ℝ)) (exp (height (log N)))):ℝ)) < N := by
    linarith [mul_lt_mul_of_pos_left hv (show (0:ℝ)<N by positivity)]
  have hz : 4*(lengthAt (log N)*#(bad (2*(N:ℝ)) (exp (height (log N))))) < N := by
    exact_mod_cast hy
  omega

/-- Larger than the block length suffices for privacy. -/
theorem private_site (hi : i<m) (hj : j<m) (hp : m≤p) (ha : p∣a+i) (hb : p∣a+j) :
    i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have := Nat.le_of_dvd (by omega : 0 < a+j-(a+i)) (Nat.dvd_sub hb ha);omega
  · exact h
  have := Nat.le_of_dvd (by omega : 0 < a+i-(a+j)) (Nat.dvd_sub ha hb);omega

end
end SparseSurgery
end
