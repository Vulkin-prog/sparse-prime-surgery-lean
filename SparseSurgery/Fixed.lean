module

public import SparseSurgery.BasisData
public import SparseSurgery.Baire

/-! # All fixed Rankin cutoffs, and the exact threshold in Lemma 2.3 -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {c d L : ℝ}

theorem base_identity (h : large L) : baseScale L = √2*log L*unitScale L := by
  have hj : 0<log L := by linarith [h.2.1]
  have hu : 0<unitScale L := by linarith [unit_ge h]
  have hx : (√2*log L*unitScale L)^2=L*log L := by
    rw [mul_pow,mul_pow,sq_sqrt (by norm_num)]
    linarith [congrArg (fun t => t * log L) (unit_eq h)]
  rw [baseScale,← hx,sqrt_sq (by positivity)]

theorem fixed_tilt (h : large L) (hc : 0<c) (hu' : 2*c≤unitScale L) :
    c*height L/L ≤ 1/2 := by
  obtain ⟨_,hx,hu,_⟩ := height_bounds h
  have hj : 0<log L := by linarith [h.2.1]
  rw [div_le_iff₀ h.1]
  linarith [unit_eq h,mul_le_mul_of_nonneg_left hx hc.le,
    mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ log L*unitScale L)]

theorem all_cutoffs (h : large L) (hc : 0<c) (hu' : 2*c≤unitScale L)
    (hs : -log (min c 1)≤unitScale L/4) :
    (#(bad (4*exp L) (cutoff L c)):ℝ) ≤ exp (L-c*height L+unitScale L) := by
  obtain ⟨ha,_,hu₁,hd⟩ := height_bounds h
  have hL := h.1
  have hj : 0<log L := by linarith [h.2.1]
  have hu : 0<unitScale L := by linarith
  have ht : 0<height L := by linarith [mul_pos hj hu]
  have hv : 0<height L/L*height L := by positivity
  have hη := fixed_tilt h hc hu'
  have hx : (4*exp L)^(1-c*height L/L) ≤ exp (3+L-c*height L) := by
    rw [rpow_def_of_pos (by positivity),exp_le_exp,log_mul (by norm_num) (by positivity),log_exp]
    have ht' := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num))
      (show 0≤1-c*height L/L by linarith)
    linarith [div_mul_cancel₀ (c*height L) hL.ne',div_pos (mul_pos hc ht) hL]
  apply (rankin (by positivity) hη _).trans
  apply le_trans (mul_le_mul_of_nonneg_right hx (by positivity))
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_exp]
  have hm := euler_log (by positivity : 0<c*height L/L) (hη.trans (by norm_num))
    (one_lt_exp_iff.mpr (div_pos ht hc))
  rw [log_exp,show c*height L/L*(height L/c)=height L/L*height L by field_simp] at hm
  have hlog : log (2*(1+4*(height L/c))) ≤ unitScale L/10-log (min c 1) := by
    have hx : 1≤L := by linarith
    have hm : 0<min c 1 := by positivity
    have hs := log_le_log (by positivity : 0<2*(1+4*(height L/c)))
      (show 2*(1+4*(height L/c)) ≤ 10*L/min c 1 by
        apply le_trans (b:=2*(1+4*(height L/min c 1)))
        · gcongr;exact min_le_left _ _
        field_simp
        linarith [min_le_right c 1])
    rw [Real.log_div (by positivity) hm.ne',Real.log_mul (by norm_num) hL.ne'] at hs
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num),unit_ge h,h.2.1]
  have he : 38*exp (height L/L*height L)/(height L/L*height L) ≤
      13*unitScale L/25 := by
    rw [div_le_iff₀ hv]
    linarith [tilted_exp h,mul_le_mul_of_nonneg_right (tilt_range h).1 hu.le,
      mul_pos hj hu]
  unfold cutoff
  linarith

/-- Final estimate of Lemma 2.2, with a negative explicit remainder instead of the little-o term. -/
theorem fixed_d (hd : 0<d) :
    ∀ᶠ N : ℕ in atTop, (#(bad (4*(N:ℝ)) (exp (d*baseScale (log N)))):ℝ) ≤
      N * exp (-(baseScale (log N)/(2*d))-unitScale (log N)) := by
  let c := 1/(d*√2)
  have hc : 0<c := by unfold c;positivity
  have hu : ∀ᶠ L in atTop, large L ∧
      c*log L*unitScale L+unitScale L≤edge c L ∧
      2*c≤unitScale L ∧ -4*log (min c 1) ≤ unitScale L :=
    eventually_large.and ((edge_gap hc).and ((unit_top.eventually_ge_atTop _).and
      (unit_top.eventually_ge_atTop _)))
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually hu,eventually_gt_atTop 0] with N h hn
  let L := log N
  obtain ⟨h,he,h₁,h₂⟩ := h
  change large L at h
  have hb := all_cutoffs h hc h₁ (by change -4*log (min c 1)≤unitScale L at h₂;linarith)
  have hx : exp L=N := exp_log (Nat.cast_pos.mpr hn)
  rw [hx] at hb
  have hd' : d*baseScale L≤height L/c := by
    rw [le_div_iff₀ hc,base_identity h]
    have hj : 0<log L := by linarith [h.2.1]
    have ht : d*(√2*log L*unitScale L)*c=log L*unitScale L := by
      unfold c
      field_simp
    rw [ht]
    linarith [(height_bounds h).1,unit_ge h]
  have hv : baseScale L/(2*d) = c*log L*unitScale L := by
    rw [base_identity h]
    unfold c
    field_simp
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  apply le_trans (b:=(#(bad (4*(N:ℝ)) (cutoff L c)):ℝ))
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro n h
    obtain ⟨hh,hg⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hh,fun p hp ho => (hg p hp ho).trans (exp_le_exp.mpr hd')⟩
  apply hb.trans
  change _ ≤ (N:ℝ) * exp (-(baseScale L/(2*d))-unitScale L)
  rw [hv]
  conv_rhs => arg 1; rw [← hx]
  rw [← exp_add,exp_le_exp]
  change c*log L*unitScale L+unitScale L ≤ edge c L at he
  unfold edge at he
  linarith [(height_bounds h).2.2.1]

/-- Every shorter block inherits the article's cutoff M (log N)² at the same starts. -/
theorem more_pivots {N m : ℕ} (h : large (log N)) (hm : m≤lengthAt (log N)) :
    N < 4*#(good N m ((m:ℝ)*(log N)^2)) := by
  apply lt_of_lt_of_le (many_starts h)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro a ha
  obtain ⟨ha,hp⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha,?_⟩
  intro j hj
  obtain ⟨p,hq,ho,hy⟩ := hp j (hj.trans_le hm)
  have hx : (m:ℝ) ≤ exp (height (log N)-unitScale (log N)) :=
    (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))
  have hu : (log N)^2 ≤ exp (unitScale (log N)) := by
    rw [← log_le_iff_le_exp (pow_pos h.1 2),log_pow]
    norm_num
    linarith [h.2.1,unit_ge h]
  refine ⟨p,hq,ho,lt_of_le_of_lt ?_ hy⟩
  exact (mul_le_mul hx hu (by positivity) (by positivity)).trans_eq (by rw [← exp_add,sub_add_cancel])

/-- The exact floor and ceiling convention of Lemma 2.3, with a positive fraction of starts. -/
theorem original_pivots {C : ℝ} (hC : 0<C) :
    ∀ᶠ N : ℕ in atTop, let m := ⌈C*(published N:ℝ)⌉₊
      N < 4*#(good N m ((m:ℝ)*(log N)^2)) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually eventually_large,ht.eventually (beats_fixed (C+1))] with N h hx
  apply more_pivots h
  have hm : 0≤C*(published N:ℝ) := by positivity
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (Nat.ceil_lt_add_one hm).le.trans
  apply le_trans _ hx
  let b := √(log N*log (log N)/2)
  have hh : (published N:ℝ)≤exp b := Nat.floor_le (exp_pos _).le
  change _ ≤ (C+1)*exp b
  linarith [mul_le_mul_of_nonneg_left hh hC.le,one_le_exp_iff.mpr (by unfold b;positivity : 0≤b)]


end
end SparseSurgery
end
