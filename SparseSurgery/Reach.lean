module

public import SparseSurgery.BasisData
public import SparseSurgery.Diagonal

/-! # Prescribed words at an arbitrary cofinal set of scales -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {f : ℕ → ℤ} {a m N : ℕ} {Y : ℝ}

theorem occurs_local (m : ℕ → ℕ) (w : ℕ → ℕ → ℤ) : Local (occurs m w) := by
  rintro N f g he ⟨a,ha,hb,hw⟩
  exact ⟨a,ha,hb,fun j hj => (he (a+j) (by omega)).trans (hw j hj)⟩

/-- A fixed location works for all words on the same block. -/
theorem implement (hf : Signs f) (ha : available a m Y) (w : ℕ → ℤ)
    (hw : ∀ j < m, w j=1 ∨ w j= -1) (hy : 0<Y) (hm : m≤Y) :
    ∃ g : ℕ → ℤ, Signs g ∧ Budget f g (m/Y) ∧
      (∀ n : ℕ, (n:ℝ)≤Y → g n=f n) ∧ ∀ j<m, g (a+j)=w j := by
  unfold available at ha
  choose! p hp using ha
  have hsep (i) (hi : i ∈ range m) (j) (hj : j ∈ range m) (h : p j∣a+i) : j=i := by
    have hq := hp j (mem_range.mp hj)
    exact private_site (mem_range.mp hj) (mem_range.mp hi)
      (Nat.cast_le.mp (hm.trans hq.2.2.le)) (Nat.dvd_of_mem_primeFactors hq.1) h
  obtain ⟨E,hE,hc,he⟩ := repair hf (range m) (a+·) w p
    (fun j hj => hw j (mem_range.mp hj)) (fun i hi => hp i (mem_range.mp hi)) hsep
  have hcard : #E ≤ m := hc.trans ((card_filter_le _ _).trans (card_range m).le)
  refine ⟨flip E f,flip_signs hf E,fun P => ?_,fun n hn => flip_small hf ?_,
    fun j hj => he j (mem_range.mpr hj)⟩
  · exact (flip_price f E P).trans ((cost_above hy (fun q h => (hE q h).2)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hy.le))
  exact fun q h => Nat.cast_lt.mp (hn.trans_lt (hE q h).2)

theorem height_top : Tendsto height atTop atTop := by
  apply tendsto_atTop_mono' _ _ unit_top
  filter_upwards [eventually_large] with L h
  have hj : 0<log L := by linarith [h.2.1]
  have hu : 0<unitScale L := by linarith [unit_ge h]
  linarith [(height_bounds h).1,mul_pos hj hu]

theorem feasible (hf : Signs f) (T : ℕ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ N : ℕ in atTop, T<N ∧ ∃ a : ℕ, N≤a ∧ a+lengthAt (log N)≤2*N ∧
    ∀ m : ℕ, m ≤ lengthAt (log N) → ∀ w : ℕ → ℤ, (∀ j<m, w j=1 ∨ w j= -1) →
      ∃ g, Signs g ∧ Budget f g r ∧ (∀ x ≤ T, g x = f x) ∧ (∀ j<m, g (a+j)=w j) := by
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs := tendsto_exp_neg_atTop_nhds_zero.comp (unit_top.comp hL)
  have hY := (tendsto_exp_atTop.comp (height_top.comp hL)).eventually_ge_atTop (T:ℝ)
  filter_upwards [eventually_gt_atTop T,hL.eventually eventually_large,
    hs.eventually (gt_mem_nhds hr),hY] with N hn h ht hY'
  change large (log N) at h
  change exp (-unitScale (log N)) < r at ht
  change (T:ℝ) ≤ exp (height (log N)) at hY'
  have hcount := many_starts h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(good N (lengthAt (log N)) (exp (height (log N))))
    by omega)
  obtain ⟨ha,hav⟩ := mem_filter.mp ha
  obtain ⟨hal,hau⟩ := mem_Icc.mp ha
  obtain ⟨_,hm,hc⟩ := length_bound h
  rw [exp_log (Nat.cast_pos.mpr (by omega : 0<N))] at hm
  have hm' : 2*lengthAt (log N) ≤ N := by exact_mod_cast hm
  refine ⟨hn,a,hal,by omega,?_⟩
  intro m hm w hw
  have hb := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (exp_pos _).le).trans hc
  have hh := (height_bounds h).2.2.1
  have hy := (div_le_one (exp_pos _)).mp
    (hb.trans (exp_le_one_iff.mpr (by linarith)))
  obtain ⟨g,hg,hd,hp,hg'⟩ := implement hf (fun j hj => hav j (hj.trans_le hm))
    w hw (exp_pos _) hy
  exact ⟨g,hg,fun P => (hd P).trans (hb.trans ht.le),
    fun x hx => hp x ((Nat.cast_le.mpr hx).trans hY'),hg'⟩

/-- Arbitrary cofinal choices of the allowed scales. Only those scales need admissible words. -/
theorem reach {D : Set ℕ} {m : ℕ → ℕ} {w : ℕ → ℕ → ℤ}
    (ha : ∃ᶠ N : ℕ in atTop, N ∈ D ∧ m N ≤ lengthAt (log N) ∧
      ∀ j<m N, w N j=1 ∨ w N j= -1) :
    Reachable D (occurs m w) := by
  intro f hf T r hr
  obtain ⟨N,⟨hN,hm,hw⟩,hn,a,h₁,h₂,h₃⟩ := (ha.and_eventually (feasible hf T hr)).exists
  obtain ⟨g,hg,hc,hp,ht⟩ := h₃ (m N) hm (w N) hw
  exact ⟨N,hN,hn,g,hg,hc,hp,a,h₁,by omega,ht⟩

end
end SparseSurgery
end
