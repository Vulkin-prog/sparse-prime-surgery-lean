module

public import SparseSurgery.BasisData
public import SparseSurgery.Critical

/-! # The relative metric and stabilization at finite sites -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {σ r : ℝ} {f g u : ℕ → ℤ}

theorem cap_exact (σ : ℝ) (f g : ℕ → ℤ) (r : ℝ) :
    Cap σ f g r ↔ Summable (fee σ f g) ∧ (∑' p,fee σ f g p) ≤ r := by
  refine ⟨cap_sum,?_⟩
  rintro ⟨hs,hb⟩ P
  exact (hs.sum_le_tsum P (fun p _ => fee_nonneg σ f g p)).trans hb

theorem cap_symm (hc : Cap σ f g r) : Cap σ g f r := by
  intro P
  simpa only [fee,ne_comm] using hc P

theorem small_ball {T : ℕ} (hs : 0≤σ) (hf : Signs f) (hg : Signs g)
    (h : Cap σ f g (((T:ℝ)+1)^(-σ)/2)) :
    ∀ n≤T,g n=f n := by
  intro n hn
  by_cases hz : n=0
  · simp [hz,hg.1,hf.1]
  apply agree hg hf
  intro p hp hd
  by_contra he
  have ht := h {p}
  rw [sum_singleton,fee,ite_eq_left (show p.Prime ∧ f p≠g p from ⟨hp,Ne.symm he⟩)] at ht
  have hb : (p:ℝ)≤T := by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd).trans hn
  have hw := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hp.pos)
    (show (p:ℝ) ≤ T+1 by linarith) (show -σ≤0 by linarith)
  have hp' : 0<((T:ℝ)+1)^(-σ) := by positivity
  linarith

theorem separated (hs : 0≤σ) (hf : Signs f) (hg : Signs g) (h : Cap σ f g 0) : f=g := by
  funext n
  exact (small_ball (T:=n) hs hf hg (fun P => (h P).trans (by positivity)) n le_rfl).symm

theorem family_normal (hs : σ≤1) (hf : Signs f) (hn : Normal f) (hg : g∈family σ f) :
    Normal g := by
  obtain ⟨hg,r,h⟩ := hg
  exact stable hf hg (cap_budget hs h) hn

/-- Every Cauchy sequence stabilizes site by site and converges in the power metric. -/
theorem complete (hs : 0≤σ) (v : ℕ → ℕ → ℤ) (hv : ∀ i,v i∈family σ f)
    (hc : IsCauchy σ v) :
    ∃ g ∈ family σ f, (∀ n, ∀ᶠ i in atTop, v i n=g n) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, Cap σ (v i) g ε := by
  have h (n : ℕ) : ∃ z : ℤ, ∀ᶠ i in atTop, v i n=z := by
    obtain ⟨K,hK⟩ := hc (((n:ℝ)+1)^(-σ)/2) (by positivity)
    refine ⟨v K n, (eventually_ge_atTop K).mono fun i hi => ?_⟩
    exact small_ball hs (hv K).1 (hv i).1 (hK K le_rfl i hi) n le_rfl
  choose g hg using h
  have hlim (ε : ℝ) (he : 0<ε) : ∀ᶠ i in atTop, Cap σ (v i) g ε := by
    obtain ⟨K,hK⟩ := hc ε he
    filter_upwards [eventually_ge_atTop K] with i hi
    intro P
    have ht : ∀ᶠ j in atTop, ∀ p ∈ P, v j p=g p :=
      (eventually_all_finset _).mpr (fun p _ => hg p)
    obtain ⟨j,hj,hv⟩ := ((eventually_ge_atTop K).and ht).exists
    apply le_trans _ (hK i hi j hj P)
    exact sum_le_sum fun p hp => by simp only [fee,hv p hp];exact le_rfl
  refine ⟨g,⟨?_,?_⟩,hg,hlim⟩
  · refine ⟨?_,?_,?_⟩
    · obtain ⟨i,hi⟩ := (hg 0).exists
      exact hi.symm.trans (hv i).1.1
    · intro n hn
      obtain ⟨i,hi⟩ := (hg n).exists
      rw [← hi]
      exact (hv i).1.2.1 n hn
    intro a b
    obtain ⟨i,hi,hj,hk⟩ := ((hg a).and ((hg b).and (hg (a*b)))).exists
    rw [← hi,← hj,← hk,(hv i).1.2.2]
  obtain ⟨i,hi⟩ := (hlim 1 one_pos).exists
  obtain ⟨r,hr⟩ := (hv i).2
  exact ⟨_,cap_add hr hi⟩

end
end SparseSurgery
end
