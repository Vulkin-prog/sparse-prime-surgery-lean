module

public import SparseSurgery.Exponents

/-! # Finite packing at the critical power scale -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
@[expose] public section


variable {N D m : ℕ} {c : ℝ}

theorem pack_loss {U V Y : ℝ} (hy : 0<Y) (hd : 0<D)
    (hu : 1≤U) (hv : 1≤V) (hm : (m:ℝ) ≤ U)
    (hk : (((N+1)/D:ℕ):ℝ) ≤ V)
    (h₁ : 8*U*(#(bad (2*(N:ℝ)) Y):ℝ) ≤ D)
    (h₂ : 8*V*U^2 ≤ Y) (h₃ : 8*V*U^2 ≤ D) :
    m≤D ∧ (m:ℝ)<Y ∧ loss N D m (((N+1)/D-1)*m) Y < (D:ℝ)-m+1 := by
  have h₄ : U ≤ V*U^2 := by nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg U)]
  have hu' : 8*U≤D := by linarith
  have hd' : (0:ℝ)<D := by positivity
  have hh : ((((N+1)/D-1:ℕ)):ℝ) ≤ V :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hk
  have hb : (m:ℝ)*((((N+1)/D-1)*m:ℕ):ℝ) ≤ V*U^2 := by
    push_cast
    rw [show ∀ x : ℝ, (m:ℝ)*(x*m)=x*(m:ℝ)^2 by intro x;ring]
    gcongr
  have hb' := mul_le_mul_of_nonneg_right hb
    (show 0≤(D:ℝ)/Y+1 by positivity)
  have hs : V*U^2*((D:ℝ)/Y) ≤ D/8 := by
    rw [← mul_div_assoc,div_le_iff₀ hy]
    linarith [mul_le_mul_of_nonneg_right h₂ hd'.le]
  have ht := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) (#(bad (2*(N:ℝ)) Y)))
  refine ⟨Nat.cast_le.mp (by linarith : (m:ℝ)≤D),by linarith,?_⟩
  unfold loss
  linarith

/-- The entire exclusion and cost calculation needs only three length tests. -/
theorem pack (hc : 0<c) (hc' : c≤1) (h : large (log N)) (hs : -log c ≤ unitScale (log N)/4)
    (hd : 0<D) (hd' : D≤N) (hm : (m:ℝ)≤room (log N))
    (hw : (N:ℝ)+1≤D*capacity (log N) c) :
    m≤D ∧ (m:ℝ)<cutoff (log N) c ∧
    loss N D m (((N+1)/D-1)*m) (cutoff (log N) c) < (D:ℝ)-m+1 ∧
      ((((N+1)/D)*m:ℕ):ℝ)*(cutoff (log N) c)^(-(c^2)) ≤ exp (-unitScale (log N)) := by
  have he : exp (log N) = N := exp_log (Nat.cast_pos.mpr (hd.trans_le hd'))
  have hs' := power_bounds h hc hc' hs
  rw [he] at hs'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs'
  have hu : 1≤room (log N) := one_le_exp_iff.mpr (by
    linarith [(height_bounds h).2.2.1])
  have hv : 1≤capacity (log N) c := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<D by positivity)
    linarith [show (D:ℝ)≤N by exact_mod_cast hd']
  have hp : 0<capacity (log N) c := lt_of_lt_of_le zero_lt_one hv
  have hy : 0<cutoff (log N) c := exp_pos _
  have hk : (((N+1)/D:ℕ):ℝ) ≤ capacity (log N) c := by
    apply Nat.cast_div_le.trans
    rw [div_le_iff₀ (by positivity),mul_comm,Nat.cast_add,Nat.cast_one]
    exact hw
  have hp' := pack_loss hy hd hu hv hm hk
    (le_of_mul_le_mul_right (h₁.trans ((le_add_of_nonneg_right zero_le_one).trans hw)) hp)
    h₂ (le_of_mul_le_mul_right (h₃.trans ((le_add_of_nonneg_right zero_le_one).trans hw)) hp)
  refine ⟨hp'.1,hp'.2.1,hp'.2.2,?_⟩
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hk hm (Nat.cast_nonneg _) hp.le)
    (by positivity)).trans h₄

/-- A single guarded program freezes every site through the threshold. -/
theorem pack_window (hc : 0<c) (hc' : c≤1) (h : large (log N)) (hs : -log c ≤ unitScale (log N)/4)
    (hd : 0<D) (hd' : D≤N) (hw : (N:ℝ)+1≤D*capacity (log N) c)
    {H ℓ q : ℕ} (hm : (sites ℓ q:ℝ)≤room (log N)) (hh : 2*D≤H) (hl : 0<ℓ)
    {f : ℕ → ℤ} (hf : Signs f) :
    ∃ g, Signs g ∧ (∃ E, Supported f g E) ∧ Cap (c^2) f g (exp (-unitScale (log N))) ∧
      (∀ n : ℕ, (n:ℝ)≤cutoff (log N) c → g n=f n) ∧
      ∀ x : ℕ, N≤x → x+H≤2*N+1 → q ≤ #(beginnings g x H ℓ) := by
  obtain ⟨hm',hy,hloss,hcost⟩ := pack hc hc' h hs hd hd' hm hw
  let I := range ((N+1)/D)
  have hcell (i) (hi : i∈I) : 0<N+i*D ∧ N+i*D+D ≤ 2*N+1 := by
    have hx := (Nat.le_div_iff_mul_le hd).mp (Nat.succ_le_iff.mpr (mem_range.mp hi))
    rw [Nat.succ_mul] at hx
    omega
  have hcard : #I=(N+1)/D := card_range _
  rw [← hcard] at hloss hcost
  obtain ⟨g,E,hg,hE,_,_,ht,ha,hb⟩ := distributed hf I (fun i => N+i*D)
    (fun _ => burst ℓ) hcell (by intros;unfold burst;split <;> simp) hm' hy hloss
  exact ⟨g,hg,⟨E,hE⟩,fun P => (hb (c^2) (sq_nonneg _) P).trans hcost,ha,
    fun _ hx hu => cover hl hd hh ht hx hu⟩

end
end SparseSurgery
end
