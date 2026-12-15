module

public import SparseSurgery.BasisData
public import SparseSurgery.Schedules

/-! # Guarded words and deterministic moving windows -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {g : ℕ → ℤ} {x a H ℓ q b D N : ℕ}

theorem intense_local (H ℓ q : ℕ → ℕ) : Local (Intense H ℓ q) := by
  rintro N f g he ⟨h,ha⟩
  refine ⟨h,?_⟩
  intro x hx hw
  apply (ha x hx hw).trans
  apply card_le_card
  intro n hn
  obtain ⟨hn,hd,hb⟩ := mem_filter.mp hn
  have hn' := (mem_Icc.mp hn).2
  have hl := (mem_Icc.mp hn).1
  refine mem_filter.mpr ⟨hn,?_,fun j hj => ?_⟩
  · rwa [he (n-1) (by omega),he n (by omega)]
  rw [he (n+j) (by omega),he n (by omega),hb j hj]

/-- Each internal guard supplies a different counted start. -/
theorem burst_count (hl : 0<ℓ) (ha : x≤a) (hb : a+sites ℓ q ≤ x+H)
    (hw : ∀ j<sites ℓ q, g (a+j)=burst ℓ j) :
    q ≤ #(beginnings g x H ℓ) := by
  rw [← card_range q]
  apply card_le_card_of_injOn (fun i => a+i*(ℓ+1)+1)
  · intro i hi
    have ht := Nat.mul_le_mul_right (ℓ+1) (mem_range.mp (show i∈range q from hi))
    rw [Nat.succ_mul] at ht
    unfold sites at hb hw
    have hh (j) (hj : j<ℓ) : g (a+i*(ℓ+1)+1+j)=1 := by
      rw [show a+i*(ℓ+1)+1+j=a+(i*(ℓ+1)+(1+j)) by omega,hw _ (by omega)]
      unfold burst
      rw [mul_comm i,Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1+j<ℓ+1)]
      simp
    have hz : g (a+i*(ℓ+1)+1)=1 := by simpa using hh 0 hl
    change a+i*(ℓ+1)+1 ∈ beginnings g x H ℓ
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_,fun j hj => (hh j hj).trans hz.symm⟩
    rw [Nat.add_sub_cancel,hw _ (by omega),hz]
    simp [burst]
  intro i _ j _ he
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos ℓ)
    (Nat.add_left_cancel (Nat.add_right_cancel he))

/-- Every window of at least twice the cell width contains a full cell. -/
theorem full_cell (hd : 0<D) (hh : 2*D≤H) (hx : N≤x) (hu : x+H≤2*N+1) :
    ∃ i ∈ range ((N+1)/D), x ≤ N+i*D ∧ N+i*D+D ≤ x+H := by
  let i := (x-N)/D+1
  have hi : i*D=(x-N)/D*D+D := by simp [i,add_mul]
  have hb : i*D ≤ x-N+D := by
    rw [hi,mul_comm ((x-N)/D)]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hg : x-N < i*D := by rw [mul_comm];exact Nat.lt_mul_div_succ _ hd
  refine ⟨i,mem_range.mpr ?_,by omega,by omega⟩
  rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le hd,Nat.succ_mul]
  omega

/-- From one prescribed burst per cell to all moving origins, including the right endpoint. -/
theorem cover (hl : 0<ℓ) (hd : 0<D) (hh : 2*D ≤ H)
    (hw : ∀ i ∈ range ((N+1)/D), Witness ∅ (N+i*D) D (sites ℓ q) (burst ℓ) g)
    (hx : N≤x) (hu : x+H≤2*N+1) :
    q ≤ #(beginnings g x H ℓ) := by
  obtain ⟨i,hi,ha,hb⟩ := full_cell hd hh hx hu
  obtain ⟨a,hl',hu',ht,_⟩ := hw i hi
  exact burst_count hl (ha.trans hl') (hu'.trans hb) ht

end
end SparseSurgery
end
