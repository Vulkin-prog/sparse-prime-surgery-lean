module

public import SparseSurgery.BasisData
public import SparseSurgery.Program

/-! # Total variation and first moments for the actual origin law -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


theorem normalized : HasSum atom 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (1:ℝ)).mul_left (exp (-1))
  rw [← Real.exp_eq_exp_ℝ,← exp_add,neg_add_cancel,exp_zero] at h
  change HasSum (fun i => atom i) 1
  simpa [atom,div_eq_mul_inv] using h

theorem poisson_bounds (A : Set ℕ) : 0≤poisson A ∧ poisson A≤1 := by
  let p := fun k : ℕ => if k∈A then atom k else 0
  have hn (k) : 0≤p k := by unfold p atom;split <;> positivity
  have ht (k) : p k≤atom k := by unfold p atom;split <;> first | exact le_rfl | positivity
  exact ⟨tsum_nonneg hn,((normalized.summable.of_nonneg_of_le hn ht).tsum_le_tsum
    ht normalized.summable).trans_eq normalized.tsum_eq⟩

theorem event_le (P : Finset ℕ) (z : ℕ → ℕ) (A : Set ℕ) :
    |observed P z A-poisson A|≤1 := by
  have h : observed P z A ≤ 1 := by
    by_cases he : #P=0
    · simp [observed,he]
    exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he))).mpr
      (Nat.cast_le.mpr (card_filter_le _ _))
  have ht : 0≤observed P z A := by unfold observed; positivity
  obtain ⟨hn,hu⟩ := poisson_bounds A
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Every divergent origin-wise lower bound yields the maximal possible TV discrepancy. -/
theorem law_bound (P : Finset ℕ) (z : ℕ→ℕ) (q : ℕ) (hP : P.Nonempty)
    (hz : ∀ x ∈ P, q ≤ z x) :
    (q:ℝ)≤mean P z ∧ (∑ k ∈ range q,atom k) ≤ tv P z ∧ tv P z ≤ 1 := by
  have ht : 1 ∈ upperBounds (Set.range (fun A => |observed P z A-poisson A|)) := by
    rintro _ ⟨A,rfl⟩
    exact event_le _ _ _
  refine ⟨?_,?_,csSup_le (Set.range_nonempty _) (fun _ h => ht h)⟩
  · rw [mean,le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hP)),mul_comm]
    simpa using sum_le_sum (s:=P) (fun x h => (Nat.cast_le (α:=ℝ)).mpr (hz x h))
  let A : Set ℕ := {k | k<q}
  have he : observed P z A=0 := by
    simp [observed]
    exact Or.inl fun x h => not_lt.mpr (hz x h)

  have hp : poisson A=∑ k ∈ range q,atom k := by
    rw [poisson,tsum_eq_sum (s:=range q) (by intro k hk; simp [A,mem_range.mpr.mt hk])]
    exact sum_congr rfl fun k hk => ite_eq_left (mem_range.mp hk)
  apply le_trans _ (le_csSup ⟨1,ht⟩ (Set.mem_range_self A))
  rw [he,zero_sub,abs_neg,abs_of_nonneg (poisson_bounds _).1,hp]

theorem divergence {a : ℝ → ℝ} {g : ℕ → ℤ} {X : ℕ → ℕ} (hx : StrictMono X)
    (hp : ∀ i, Program a (X i) g) : Diverges a g X := by
  have hb (i : ℕ) : (quota (log (X i)):ℝ)≤mean (domain a (X i)) (count a g (X i)) ∧
      (∑ k ∈ range (quota (log (X i))),atom k) ≤ tv (domain a (X i)) (count a g (X i)) ∧
      tv (domain a (X i)) (count a g (X i)) ≤ 1 := by
    obtain ⟨_,_,hh,_,hz⟩ := hp i
    apply law_bound
    · exact ⟨X i,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
    intro x h
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact hz x hl (by dsimp only;omega)
  have ht := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hx.tendsto_atTop)
  have hq : Tendsto (fun i => quota (log (X i))) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp
      ((unit_top.comp ht).atTop_div_const (by norm_num : (0:ℝ)<8)))
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (normalized.tendsto_sum_nat.comp hq) tendsto_const_nhds
    (Eventually.of_forall fun i => (hb i).2.1) (Eventually.of_forall fun i => (hb i).2.2),?_⟩
  exact tendsto_atTop_mono (fun i => (hb i).1) (tendsto_natCast_atTop_atTop.comp hq)

end
end SparseSurgery
end
