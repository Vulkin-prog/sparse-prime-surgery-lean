module

public import SparseSurgery.BasisData
public import SparseSurgery.Volume

/-! # Predictable flips, conditional prefix law and infinite product law -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


open MeasureTheory
open scoped ENNReal

variable {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
  {μ : Measure Ω} {R : Ω → S} {X : Ω → ℕ → Bool} {K : Strategy S}

omit [MeasurableSpace S] in
theorem triangular_bits (K : Strategy S) (s : S) (n : ℕ) :
    Function.Bijective (truncate K s n) := by
  apply Function.Injective.bijective_of_finite
  intro x y h
  have he (k : ℕ) : ∀ i : ↥(Iic n), i.val=k → x i=y i := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rintro i rfl
      have hx : (fun j : Fin i.val => x ⟨j.val,mem_Iic.mpr
          (le_trans j.isLt.le (mem_Iic.mp i.property))⟩) =
          (fun j : Fin i.val => y ⟨j.val,mem_Iic.mpr
          (le_trans j.isLt.le (mem_Iic.mp i.property))⟩) :=
        funext fun j => ih j.val j.isLt _ rfl
      have ht := congrFun h i
      unfold truncate at ht
      rw [hx] at ht
      exact Bool.xor_left_inj.mp ht
  exact funext fun i => he i.val i rfl

theorem heads_measurable (h : Measurable X) (n : ℕ) :
    Measurable (fun ω => headBits n (X ω)) :=
  Measurable.of_eval fun _ => h.eval

theorem strategy_measurable (hK : ∀ i,Measurable (K i)) {n : ℕ} (x : Bits n) :
    Measurable (fun s => truncate K s n x) := by
  apply Measurable.of_eval
  intro i
  unfold truncate
  exact (measurable_of_countable (fun b : Bool => xor (x i) b)).comp
    ((hK i.val).comp (measurable_id.prodMk measurable_const))

theorem output_measurable (hR : Measurable R) (hX : Measurable X) (hK : ∀ i,Measurable (K i)) :
    Measurable (fun ω => output K (R ω) (X ω)) := by
  apply Measurable.of_eval
  intro i
  unfold output
  exact (measurable_of_countable (fun b : Bool × Bool => xor b.1 b.2)).comp
    ((hX.eval (a:=i)).prodMk ((hK i).comp
      (hR.prodMk (Measurable.of_eval fun j => hX.eval (a:=j.val)))))

/-- Preserving the conditional law is stronger than preserving the unconditional one. -/
theorem stays_fair (hR : Measurable R) (hX : Measurable X) (hK : ∀ i,Measurable (K i))
    (h : Fair μ R X) : Fair μ R (fun ω => output K (R ω) (X ω)) := by
  intro n z B hB
  let C (w : Bits n) := B ∩ {s | truncate K s n w = z}
  let D (w : Bits n) := {ω | R ω ∈ C w ∧ headBits n (X ω)=w}
  have hC (w) : MeasurableSet (C w) := hB.inter
    (measurableSet_eq_fun (strategy_measurable hK w) measurable_const)
  have hD (w) : MeasurableSet (D w) := (hR (hC w)).inter
    (measurableSet_eq_fun (heads_measurable hX n) measurable_const)
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro u v hne
    exact Set.disjoint_left.mpr fun _ hu hv => hne (hu.2.symm.trans hv.2)
  have hc : Pairwise (Function.onFun Disjoint (fun w => R ⁻¹' C w)) := by
    intro u v hne
    apply Set.disjoint_left.mpr
    intro ω hu hv
    exact hne ((triangular_bits K (R ω) n).1 (hu.2.trans hv.2.symm))
  have hs : {ω | R ω ∈ B ∧ headBits n (output K (R ω) (X ω)) = z} = ⋃ w, D w := by
    ext ω
    change R ω ∈ B ∧ truncate K (R ω) n (headBits n (X ω)) = z ↔ _
    constructor
    · exact fun h => Set.mem_iUnion.mpr ⟨_,h,rfl⟩
    intro h
    obtain ⟨w,⟨hb,hw⟩,he⟩ := Set.mem_iUnion.mp h
    exact ⟨hb,by rw [he,hw]⟩
  have ht : R ⁻¹' B = ⋃ w, R ⁻¹' C w := by
    ext ω
    constructor
    · intro h
      obtain ⟨w,hw⟩ := (triangular_bits K (R ω) n).2 z
      exact Set.mem_iUnion.mpr ⟨w,h,hw⟩
    exact fun h => by obtain ⟨w,h⟩ := Set.mem_iUnion.mp h;exact h.1
  rw [hs,ht,measure_iUnion hd hD,measure_iUnion hc (fun w => hR (hC w)),
    tsum_fintype,tsum_fintype,sum_mul]
  exact sum_congr rfl fun w _ => h n w (C w) (hC w)

/-- Equal fair prefix laws give equal laws on the full product σ-algebra. -/
theorem same_product [IsFiniteMeasure μ] {Y : Ω → ℕ → Bool}
    (hX : Measurable X) (hY : Measurable Y) (hx : Fair μ R X) (hy : Fair μ R Y) :
    μ.map X = μ.map Y := by
  have hp (n) : μ.map (fun ω => headBits n (X ω)) = μ.map (fun ω => headBits n (Y ω)) := by
    apply Measure.ext_of_singleton
    intro w
    rw [Measure.map_apply (heads_measurable hX n) (measurableSet_singleton _),
      Measure.map_apply (heads_measurable hY n) (measurableSet_singleton _)]
    have h := (hx n w Set.univ MeasurableSet.univ).trans (hy n w Set.univ MeasurableSet.univ).symm
    simp only [Set.mem_univ,true_and] at h
    exact h
  apply Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : ℕ => Bool))
    (fun _ => Set.univ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (Set.iUnion_const _) (fun _ => univ_mem_measurableCylinders _) (fun _ => measure_ne_top _ _)
  intro B h
  rw [measurableCylinders_nat] at h
  simp only [Set.mem_iUnion,Set.mem_singleton_iff] at h
  obtain ⟨n,S,hS,rfl⟩ := h
  have hm : Measurable (headBits n) := Measurable.of_eval fun i => measurable_pi_apply i.val
  change μ.map X (headBits n ⁻¹' S) = μ.map Y (headBits n ⁻¹' S)
  rw [← Measure.map_apply hm hS,← Measure.map_apply hm hS,Measure.map_map hm hX,
    Measure.map_map hm hY]
  exact congrArg (fun m : Measure (Bits n) => m S) (hp n)

/-- Proposition 10.1 including infinite predictable changes. -/
theorem predictable [IsFiniteMeasure μ] (hR : Measurable R) (hX : Measurable X)
    (hK : ∀ i,Measurable (K i)) (h : Fair μ R X) :
    μ.map (fun ω => output K (R ω) (X ω)) = μ.map X :=
  same_product (output_measurable hR hX hK) hX (stays_fair hR hX hK h) h


end
end SparseSurgery
end
