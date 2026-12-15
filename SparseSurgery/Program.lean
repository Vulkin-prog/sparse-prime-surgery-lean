module

public import SparseSurgery.BasisData
public import SparseSurgery.Dyadic

/-! # Cofinal dyadic scales with prescribed excess intensity -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {a : ℝ → ℝ} {c σ ε : ℝ} {f g : ℕ → ℤ}

theorem local_program (a : ℝ → ℝ) : Local (Program a) := by
  rintro N f g he ⟨hj,hl,hw,h⟩
  exact ⟨hj,hl,hw,intense_local _ _ _ _ _ _ he h⟩

theorem cheap_program (hc : 0<c) (hc' : c≤1) (ha : Fits a c) :
    Cheap (Program a) (c^2) := by
  intro f hf T r hr
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hu := unit_top.comp ht
  have hw := (tendsto_exp_atTop.comp (height_top.comp ht)).eventually_ge_atTop (T:ℝ)
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp hu).eventually (gt_mem_nhds hr)
  have hs := hu.eventually_ge_atTop (-4*log c)
  have hd : ∃ᶠ N : ℕ in atTop, ∃ j : ℕ, N=2^j :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)).frequently
      (Eventually.of_forall fun j => ⟨j,rfl⟩).frequently
  obtain ⟨N,hN,hn,⟨h,h₁,h₂⟩,hw,he,hs⟩ := (hd.and_eventually
    ((eventually_gt_atTop T).and ((ht.eventually (eventually_large.and ha)).and
      (hw.and (he.and hs))))).exists
  change large (log N) at h
  change -4*log c ≤ unitScale (log N) at hs
  obtain ⟨hl,hD,hD',hcap,hroom⟩ := dyadic h hc hc' h₁ h₂
  have hx : (T:ℝ)≤cutoff (log N) c := le_trans hw (cutoff_large h hc hc')
  obtain ⟨g,hg,hE,hc,hpre,hz⟩ := pack_window hc hc' h (by linarith) hD
    (le_trans (Nat.div_le_self _ _) hD') hcap hroom (Nat.mul_div_le _ 2) hl hf
  exact ⟨N,hn,g,hg,hE,fun P => (hc P).trans (le_of_lt he),
    fun x h => hpre _ ((Nat.cast_le.mpr h).trans hx),hN,h,hD',hl,hz⟩

theorem constant_power (hs : 0<σ) (hs' : σ≤1) (ha : Fits a (√σ)) (hf : Signs f)
    (he : 0<ε) (T : ℕ) (B : ℕ → ℕ) :
    ∃ g, Signs g ∧ Summable (fee σ f g) ∧ (∑' p,fee σ f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T,g n=f n) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ ∀ i, B i<X i ∧ Program a (X i) g := by
  have hc := cheap_program (sqrt_pos_of_pos hs) (by simpa using Real.sqrt_le_sqrt hs') ha
  rw [sq_sqrt hs.le] at hc
  obtain ⟨g,hg,hd,hT,_,hx⟩ := simultaneous (local_program a) (fun _ => σ)
    (fun _ => le_rfl) (fun _ => hc) hf T he B
  exact ⟨g,hg,(cap_sum hd).1,(cap_sum hd).2.trans_lt (by linarith),
    stability hf hg (full_cost (cap_budget hs' hd)).1,hT,hx⟩

theorem all_powers (ha : ∀ c : ℝ,0<c → c≤1 → Fits a c) (hf : Signs f)
    (he : 0<ε) (T : ℕ) (B : ℕ → ℕ) :
    ∃ g, Signs g ∧ Summable (charge f g) ∧ (∑' p,charge f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T,g n=f n) ∧ (∀ τ : ℝ, 0<τ → Summable (fee τ f g)) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ ∀ i, B i<X i ∧ Program a (X i) g := by
  let s := fun i : ℕ => 1/((i:ℝ)+1)
  have hs (i) : s i ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hc (i) : Cheap (Program a) (s i) := by
    have h : 0<s i := by unfold s;positivity
    have ht : √(s i)≤1 := by simpa using Real.sqrt_le_sqrt (hs i)
    have hh := cheap_program (sqrt_pos_of_pos h) ht (ha _ (sqrt_pos_of_pos h) ht)
    rwa [sq_sqrt h.le] at hh
  obtain ⟨g,hg,hd,hT,hτ,hx⟩ := simultaneous (local_program a) s hs hc hf T he B
  have hh := full_cost (cap_budget le_rfl hd)
  refine ⟨g,hg,hh.1,hh.2.trans_lt (by linarith),stability hf hg hh.1,hT,?_,hx⟩
  intro τ h
  exact hτ τ h (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds h))

end
end SparseSurgery
end
