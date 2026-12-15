module

public import SparseSurgery.BasisData
public import SparseSurgery.Poisson

/-! # The critical coefficient is admissible, with a second-order extension -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {c L σ α ε : ℝ} {a : ℝ → ℝ} {f g : ℕ → ℤ}

theorem program_many {N : ℕ} (hp : Program a N g) : many a N g := by
  intro x hx hu
  exact (quota_grows hp.2.1).trans (hp.2.2.2.2 x hx hu)

/-- The new window threshold goes beyond the old endpoint by an unbounded logarithmic margin. -/
theorem edge_gap (hc : 0<c) :
    ∀ᶠ L in atTop, c*log L*unitScale L+unitScale L ≤ edge c L := by
  filter_upwards [eventually_large,(tendsto_log_atTop.comp tendsto_log_atTop).eventually
    (eventually_ge_atTop (14+8/c))] with L h ht
  change 14+8/c≤log (log L) at ht
  have hv : 8≤(log (log L)-14)*c := by
    rwa [← div_le_iff₀ hc,le_sub_iff_add_le']
  have hu := (height_bounds h).2.2.1
  unfold edge height
  linarith [mul_le_mul_of_nonneg_right hv (by linarith : 0≤unitScale L)]

theorem at_edge (hc : 0<c) : Fits (edge c) c := by
  filter_upwards [eventually_large,edge_gap hc] with L h ht
  have hj : 0<log L := by linarith [h.2.1]
  have hu : 0<unitScale L := by linarith [unit_ge h]
  exact ⟨le_trans (by positivity) ht,by unfold edge;linarith⟩

/-- The boundary coefficient α = √(σ/2) is included. -/
theorem fits_deficit (hs : 0<σ) (ha : 0≤α) (hc : α≤√(σ/2)) :
    Fits (deficit α) (√σ) := by
  filter_upwards [eventually_large,edge_gap (sqrt_pos_of_pos hs)] with L h ht
  have hj : 0<log L := by linarith [h.2.1]
  have hL := h.1
  have hu : 0<unitScale L := by linarith [unit_ge h]
  have hx : α*√(L*log L) ≤ √σ*log L*unitScale L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt hs.le]
    have hs' := pow_le_pow_left₀ ha hc 2
    rw [sq_sqrt (by positivity)] at hs'
    have he := congrArg (fun x => σ*log L*x) (unit_eq h)
    linarith [mul_le_mul_of_nonneg_right hs' (mul_pos hL hj).le]
  unfold edge at ht
  exact ⟨mul_nonneg ha (sqrt_nonneg _),by unfold deficit;linarith⟩

/-- Every deficit up to √L works simultaneously for the full family of positive powers. -/
theorem fits_small (hc : 0<c) (ha : ∀ᶠ L in atTop, 0≤a L ∧ a L≤√L) :
    Fits a c := by
  filter_upwards [eventually_large,edge_gap hc,ha,
    tendsto_log_atTop.eventually (eventually_ge_atTop (2/c^2))] with L h ht h₁ hj'
  have hj : 0<log L := by linarith [h.2.1]
  have hL := h.1
  have hu : 0<unitScale L := by linarith [unit_ge h]
  rw [div_le_iff₀ (by positivity)] at hj'
  have hx : √L ≤ c*log L*unitScale L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hL.le]
    linarith [unit_eq h,mul_le_mul_of_nonneg_right hj'
      (by positivity : 0≤log L*unitScale L^2)]
  unfold edge at ht
  exact ⟨h₁.1,by linarith [h₁.2]⟩

/-- Theorem 2.6 with the endpoint, higher counts and dyadic scales. -/
theorem excess (hs : 0<σ) (hs' : σ≤1) (ha : 0≤α) (hc : α≤√(σ/2))
    (hf : Signs f) (he : 0<ε) (T : ℕ) (B : ℕ → ℕ) :
    ∃ g, Signs g ∧ Summable (fee σ f g) ∧ (∑' p,fee σ f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T,g n=f n) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ Diverges (deficit α) g X ∧
        ∀ i, B i<X i ∧ Program (deficit α) (X i) g ∧ many (deficit α) (X i) g := by
  obtain ⟨g,hg,hz,hd,hn,hp,X,hx,hw⟩ := constant_power hs hs' (fits_deficit hs ha hc) hf he T B
  exact ⟨g,hg,hz,hd,hn,hp,X,hx,divergence hx (fun i => (hw i).2),
    fun i => ⟨(hw i).1,(hw i).2,program_many (hw i).2⟩⟩

/-- A single construction at the shorter window dictated by the new increase. -/
theorem shorter (hs : 0<σ) (hs' : σ≤1) (hf : Signs f) (he : 0<ε) (T : ℕ) (B : ℕ → ℕ) :
    ∃ g, Signs g ∧ Summable (fee σ f g) ∧ (∑' p,fee σ f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T,g n=f n) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ Diverges (edge (√σ)) g X ∧
        ∀ i, B i<X i ∧ Program (edge (√σ)) (X i) g := by
  obtain ⟨g,hg,hz,hd,hn,hp,X,hx,hw⟩ := constant_power hs hs' (at_edge (sqrt_pos_of_pos hs)) hf he T B
  exact ⟨g,hg,hz,hd,hn,hp,X,hx,divergence hx (fun i => (hw i).2),hw⟩

/-- Proposition A.1 holds with any exponent from zero through one half, including one third. -/
theorem appendix {d : ℝ} (hd : d ≤ 1/2) (hf : Signs f)
    (he : 0<ε) (T : ℕ) (B : ℕ → ℕ) :
    ∃ g, Signs g ∧ Summable (charge f g) ∧ (∑' p,charge f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T,g n=f n) ∧ (∀ τ : ℝ, 0<τ → Summable (fee τ f g)) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ Diverges (fun L => L^d) g X ∧
        ∀ i, B i<X i ∧ Program (fun L => L^d) (X i) g ∧ many (fun L => L^d) (X i) g := by
  have ha : ∀ c : ℝ,0<c → c≤1 → Fits (fun L => L^d) c := by
    intro c hc _
    apply fits_small hc
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L h
    exact ⟨rpow_nonneg (zero_le_one.trans h) _,by rw [sqrt_eq_rpow];exact rpow_le_rpow_of_exponent_le h hd⟩
  obtain ⟨g,hg,hz,hc,hn,hp,hs,X,hx,hw⟩ := all_powers ha hf he T B
  exact ⟨g,hg,hz,hc,hn,hp,hs,X,hx,divergence hx (fun i => (hw i).2),
    fun i => ⟨(hw i).1,(hw i).2,program_many (hw i).2⟩⟩

end
end SparseSurgery
end
