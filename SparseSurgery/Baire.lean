module

public import SparseSurgery.BasisData
public import SparseSurgery.Class

/-! # Separable components and relative residuality of both programming properties -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {σ : ℝ} {f g : ℕ → ℤ}

theorem orbit_inside (hs : 0≤σ) (hf : Signs f) : finiteOrbit f ⊆ family σ f := by
  rintro g ⟨E,rfl⟩
  exact ⟨flip_signs hf E,finite_cap hs ⟨E,fun p hp h => by dsimp only;rw [flip_prime hp,ite_eq_right h]⟩⟩

/-- Finite modifications form a countable dense subset of the entire class. -/
theorem separable (hs : 0≤σ) (hf : Signs f) :
    (finiteOrbit f).Countable ∧ finiteOrbit f ⊆ family σ f ∧
      DenseIn σ f (finiteOrbit f) := by
  refine ⟨Set.countable_range _,orbit_inside hs hf,?_⟩
  rintro g ⟨hg,r,hr⟩ ε he
  have ht := (cap_sum hr).1.hasSum
  obtain ⟨I,hi⟩ := (ht.eventually (lt_mem_nhds (show
    (∑' p, fee σ f g p)-ε < ∑' p,fee σ f g p by linarith))).exists
  change (∑' p, fee σ f g p)-ε < ∑ p ∈ I,fee σ f g p at hi
  let E := I.filter fun p => p.Prime ∧ f p ≠ g p
  have ho : flip E f ∈ finiteOrbit f := ⟨E,rfl⟩
  refine ⟨_,orbit_inside hs hf ho,ho,fun P => ?_⟩
  have hx := (cap_sum hr).1.sum_le_tsum ((P \ I) ∪ I) (fun p _ => fee_nonneg σ f g p)
  rw [sum_union sdiff_disjoint] at hx
  have ht : (∑ p ∈ P,fee σ g (flip E f) p) ≤ ∑ p ∈ P \ I,fee σ f g p := by
    rw [← filter_notMem_eq_sdiff,sum_filter]
    refine sum_le_sum fun p _ => ?_
    by_cases hp : p.Prime
    · by_cases h : p∈I
      · have hw : flip E f p = g p := by
          rw [flip_prime hp]
          rcases hf.2.1 p hp.pos with a|a <;> rcases hg.2.1 p hp.pos with b|b <;>
            simp [E,h,hp,a,b]
        simp [fee,hw,h]
      have hv : flip E f p = f p := by simp [flip_prime hp,E,h]
      simp only [fee,hv,h,not_false_eq_true,ite_true]
      simp [ne_comm]
    simp [fee,hp]
  linarith

/-- Every local recurrence property admitting arbitrarily cheap extensions is residual. -/
theorem category (hs : 0≤σ) (f : ℕ → ℤ) {A : ℕ → (ℕ → ℤ) → Prop}
    (hl : Local A) (hc : Cheap A σ) : Residual σ f (Recurrent A) := by
  let V := fun i : ℕ => {g | ∃ N : ℕ,i≤N ∧ A N g}
  refine ⟨V,fun i => ⟨?_,?_⟩,fun g _ => frequently_atTop⟩
  · rintro g hg ⟨N,hn,ha⟩
    refine ⟨(((2*N:ℕ):ℝ)+1)^(-σ)/2,by positivity,?_⟩
    exact fun k hk h => ⟨N,hn,hl _ _ _ (small_ball hs hg.1 hk.1 h) ha⟩
  rintro g ⟨hg,r,hr⟩ ε he
  obtain ⟨N,hN,k,hk,_,ht,_,ha⟩ := hc g hg i ε he
  exact ⟨k,⟨hk,_,cap_add hr ht⟩,⟨N,hN.le,ha⟩,ht⟩

/-- Proposition 2.7 for words, at the enlarged scale and with the relative topology. -/
theorem residual_words (f : ℕ → ℤ) {m : ℕ → ℕ} {w : ℕ → ℕ → ℤ}
    (ha : ∃ᶠ N : ℕ in atTop, m N ≤ lengthAt (log N) ∧
      ∀ j<m N, w N j=1 ∨ w N j= -1) : Residual 1 f (Recurrent (occurs m w)) := by
  apply category zero_le_one _ (occurs_local m w)
  intro g hg T r hr
  have ht : ∀ᶠ N : ℕ in atTop, (T:ℝ)≤exp (height (log N)) :=
    (tendsto_exp_atTop.comp (height_top.comp (tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))))).eventually_ge_atTop T
  have hs := (tendsto_exp_neg_atTop_nhds_zero.comp (unit_top.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))))).eventually (gt_mem_nhds hr)
  obtain ⟨N,⟨hm,hw⟩,hn,h,hT,hd⟩ := (ha.and_eventually
    ((eventually_gt_atTop T).and
      (((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
        eventually_large).and (ht.and hs)))).exists
  change large (log N) at h
  change exp (-unitScale (log N))<r at hd
  have hc := many_starts h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(good N (lengthAt (log N)) (exp (height (log N))))
    by omega)
  obtain ⟨ha,hav⟩ := mem_filter.mp ha
  obtain ⟨hal,hau⟩ := mem_Icc.mp ha
  obtain ⟨_,hb,hc⟩ := length_bound h
  rw [exp_log (Nat.cast_pos.mpr (by omega : 0<N))] at hb
  have hlen : 2*lengthAt (log N) ≤ N := by exact_mod_cast hb
  have hu := (height_bounds h).2.2.1
  have hy := (div_le_one (exp_pos _)).mp (hc.trans (exp_le_one_iff.mpr (by linarith)))
  unfold available at hav
  choose! p hp using hav
  have hsep (i) (hi : i∈range (m N)) (j) (hj : j∈range (m N)) (hd : p j∣a+i) : j=i := by
    have hq := hp j ((mem_range.mp hj).trans_le hm)
    exact private_site (mem_range.mp hj) (mem_range.mp hi)
      (hm.trans (Nat.cast_le.mp (hy.trans hq.2.2.le))) (Nat.dvd_of_mem_primeFactors hq.1) hd
  obtain ⟨E,hE,hcard,heq⟩ := repair hg (range (m N)) (a+·) (w N) p
    (fun i hi => hw i (mem_range.mp hi)) (fun i hi => hp i ((mem_range.mp hi).trans_le hm)) hsep
  have hh : #E≤lengthAt (log N) := hcard.trans ((card_filter_le _ _).trans
    ((card_range _).le.trans hm))
  have hsup : Supported g (flip E g) E := fun q hq hn => by rw [flip_prime hq,ite_eq_right hn]
  have hE' := fun q hh => (hE q hh).2
  have hcost := supported_cap hsup zero_le_one (exp_pos _) hE' hh
  rw [Real.rpow_neg_one,← div_eq_mul_inv] at hcost
  exact ⟨N,hn,flip E g,flip_signs hg _,⟨E,hsup⟩,
    fun P => (hcost P).trans (hc.trans hd.le),
    fun x hx => supported_small hg (flip_signs hg _) hsup hE' ((Nat.cast_le.mpr hx).trans hT),
    a,hal,by omega,fun j hj => heq j (mem_range.mpr hj)⟩

/-- Proposition 2.7 for moving counts at every individually fixed deficit that fits. -/
theorem residual_excess (f : ℕ → ℤ) {a : ℝ → ℝ} (hs : 0<σ) (hs' : σ≤1)
    (ha : Fits a (√σ)) : Residual σ f (Recurrent (Program a)) := by
  have hc := cheap_program (sqrt_pos_of_pos hs) (by simpa using Real.sqrt_le_sqrt hs') ha
  rw [sq_sqrt hs.le] at hc
  exact category hs.le _ (local_program a) hc

end
end SparseSurgery
end
