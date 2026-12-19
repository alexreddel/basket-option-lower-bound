import LeanProof.Proofs.Ranks.UniformRanks

/-! Lifting arbitrary holdings laws to uniform ranks by disintegration. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ProbabilityTheory

namespace Basket

variable {n : ℕ}

set_option maxHeartbeats 800000 in
/-- Disintegrating the uniform rank distribution over each coordinate's
quantile, then taking the product of the conditional ranks, lifts an arbitrary
holdings coupling to a rank coupling. The conditional laws include all ties. -/
theorem exists_rankCouples_map {Q : Family n} (hQ : ∀ i, Measurable (Q i))
    {law : Measure (Vec n)} (hlaw : couples Q law) :
    ∃ ranks : Measure (Vec n), rankCouples ranks ∧ Measure.map (holdings Q) ranks = law := by
  classical
  let := hlaw.1
  let κ (i : Fin n) : Kernel ℝ ℝ := condDistrib id (Q i) uniform01
  have (i : Fin n) : IsMarkovKernel (κ i) := by dsimp [κ]; infer_instance
  let F (x : Vec n) : Measure (Vec n) := Measure.pi fun i => κ i (x i)
  have (x : Vec n) : IsProbabilityMeasure (F x) := by dsimp [F]; infer_instance
  have hF : Measurable F := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_pi (ι := Fin n) (α := fun _ => ℝ)).symm
      isPiSystem_pi
    rintro _ ⟨s, hs, rfl⟩
    simp only [F, Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ =>
      ((κ i).measurable_coe (hs i (mem_univ i))).comp (measurable_pi_apply i)
  have graph (i : Fin n) :
      ∀ᵐ y ∂(Measure.map (Q i) uniform01), ∀ᵐ u ∂κ i y, Q i u = y := by
    refine Measure.ae_ae_of_ae_compProd (p := fun y => Q i y.2 = y.1) ?_
    have heq := compProd_map_condDistrib (μ := uniform01) (Y := id)
      (hQ i).aemeasurable measurable_id.aemeasurable
    change ∀ᵐ y ∂((Measure.map (Q i) uniform01) ⊗ₘ condDistrib id (Q i) uniform01),
      Q i y.2 = y.1
    rw [heq]
    exact (ae_map_iff ((hQ i).prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun ((hQ i).comp measurable_snd) measurable_fst)).mpr
      (Filter.Eventually.of_forall fun _ => rfl)
  let ranks := law.bind F
  refine ⟨ranks, ⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [Measure.bind_apply MeasurableSet.univ hF.aemeasurable]
    simp
  · intro i
    rw [Measure.map_bind hF.aemeasurable (measurable_pi_apply i).aemeasurable]
    have heq (x : Vec n) : Measure.map (fun u : Vec n => u i) (F x) = κ i (x i) :=
      (measurePreserving_eval (fun j => κ j (x j)) i).map_eq
    simp_rw [heq]
    have hm : AEMeasurable (κ i : ℝ → Measure ℝ)
        (Measure.map (fun u : Vec n => u i) law) := (κ i).aemeasurable
    rw [← Measure.bind_map (measurable_pi_apply i).aemeasurable hm, hlaw.2 i]
    change condDistrib id (Q i) uniform01 ∘ₘ (Measure.map (Q i) uniform01) = _
    rw [condDistrib_comp_map (hQ i).aemeasurable measurable_id.aemeasurable, Measure.map_id]
  · let P (i : Fin n) (y : ℝ) := ∀ᵐ u ∂κ i y, Q i u = y
    have hcoord (i : Fin n) : ∀ᵐ x ∂law, P i (x i) := by
      have h : ∀ᵐ y ∂Measure.map (fun x : Vec n => x i) law, P i y :=
        (hlaw.2 i).symm ▸ graph i
      exact ae_of_ae_map (f := fun x : Vec n => x i) (μ := law)
        (p := P i) (measurable_pi_apply i).aemeasurable h
    have htotal : ∀ᵐ x ∂law, ∀ᵐ u ∂F x, holdings Q u = x := by
      filter_upwards [ae_all_iff.mpr hcoord] with x hx
      have h' (i : Fin n) : ∀ᵐ u ∂F x, Q i (u i) = x i := by
        have hp := measurePreserving_eval (fun j => κ j (x j)) i
        have h : ∀ᵐ u ∂Measure.map (Function.eval i) (F x), Q i u = x i :=
          hp.map_eq.symm ▸ hx i
        exact ae_of_ae_map (f := fun u : Vec n => u i) (μ := F x)
          (p := fun u => Q i u = x i) hp.aemeasurable h
      filter_upwards [ae_all_iff.mpr h'] with u hu using funext hu
    change Measure.map (holdings Q) (law.bind F) = law
    calc
      Measure.map (holdings Q) (law.bind F) =
          law.bind (fun x => Measure.map (holdings Q) (F x)) :=
        Measure.map_bind hF.aemeasurable (measurable_holdings hQ).aemeasurable
      _ = law.bind Measure.dirac := by
        apply Measure.bind_congr_right
        filter_upwards [htotal] with x hx
        calc
          Measure.map (holdings Q) (F x) = Measure.map (fun _ : Vec n => x) (F x) :=
            Measure.map_congr hx
          _ = Measure.dirac x := by simp
      _ = law := Measure.bind_dirac

end Basket
