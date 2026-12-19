import LeanProof.Definitions
import LeanProof.Proofs.Finance.BasketPricing

/-! Sharp European basket pricing under dependence uncertainty. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Basket

/-- Reduction of weighted lognormal pricing to the general simultaneous attainment theorem. -/
theorem lognormal_pricing_of_theoremA (hA : TheoremA)
    {n : ℕ} (hn : 1 ≤ n) (D : ℝ) (hD : 0 < D)
    (μ σ w : Vec n) (hσ : ∀ i, 0 < σ i) (hw : ∀ i, 0 ≤ w i) :
    ∃ ν ∈ lognormalLaws μ σ, ∀ K : ℝ, ∃ p ∈ cuts n,
      sInf (basketCallPrice D w K '' lognormalLaws μ σ) =
        sSup (lognormalCutValue D μ σ w K '' cuts n) ∧
      basketCallPrice D w K ν = sInf (basketCallPrice D w K '' lognormalLaws μ σ) ∧
      lognormalCutValue D μ σ w K p = sSup (lognormalCutValue D μ σ w K '' cuts n) := by
  let Q := logQ μ σ
  let W := weightedQuantiles w Q
  have hQ : rankInput Q := logQ_rankInput μ σ hσ
  have hW : rankInput W := weightedQuantiles_rankInput hw hQ
  have marginals (ν : Measure (Vec n)) : ν ∈ lognormalLaws μ σ ↔ couples Q ν := by
    simp only [lognormalLaws, mem_ofPred_eq, couples, Q, logQ_map]

  -- Lift the optimal holdings to ranks. This also recovers the original
  -- asset laws when some holdings have weight zero.
  obtain ⟨opt, hopt, best⟩ := hA n hn W hW
    (weightedQuantiles_scoreConvex hw (logQ_scoreConvex μ σ))
  obtain ⟨ranks, hr, hrOpt⟩ := exists_rankCouples_map (fun i => (hW i).1) hopt
  let scale := fun x : Vec n => fun i => w i * x i
  have hm : Measurable scale :=
    measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i)
  have scaled (ξ : Measure (Vec n)) :
      (ξ.map (holdings Q)).map scale = ξ.map (holdings W) :=
    Measure.map_map hm (measurable_holdings fun i => (hQ i).1)
  have payoff (K : ℝ) (ν : Measure (Vec n)) :
      basketCallPrice D w K ν = D * call (ν.map scale) K := by
    unfold basketCallPrice call
    rw [integral_map hm.aemeasurable
      (show Measurable (fun x : Vec n => max (total x - K) 0) from
        (continuous_total.sub continuous_const).max continuous_const |>.measurable
      ).aestronglyMeasurable]
    rfl

  -- Evaluate each of the two tails before multiplying by its weight.
  have formula (K : ℝ) (p : Vec n) (hp : feasible p) :
      lognormalCutValue D μ σ w K p = D * cutObjective W K p := by
    simp only [lognormalCutValue, Ψ]
    rw [objective_eq_tails hW K hp]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨ha, hab, hb⟩ := feasible_cut_bounds hp i
    have hp₁ : p i ∈ Icc (0 : ℝ) 1 := ⟨hp.1 i, by linarith⟩
    have hp₂ : 1 - p i ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
    have split := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hp₂.1).2 <|
        (hQ i).2.2.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hb) le_rfl))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb).2 <|
        (hQ i).2.2.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hp₂.1 le_rfl) le_rfl))
    simp only [intervalIntegral.integral_of_le, hp₂.1, hb, zero_le_one,
      integral_Ioc_eq_integral_Ioo] at split
    change (∫ u in Ioo 0 (1 - p i), logScore (μ i) (σ i) (Z u)) +
      (∫ u in Ioo (1 - p i) 1, Q i u) =
      ∫ u in Ioo 0 1, logScore (μ i) (σ i) (Z u) at split
    rw [logQuantile_lower_integral _ _ _ hp₂, shifted_one_sub _ _ hp₁,
      logQuantile_lower_integral _ _ _ (right_mem_Icc.mpr zero_le_one)] at split
    have bottom : (∫ u in Ioo 0 (total p - p i), Q i u) =
        Real.exp (μ i + (σ i)^2 / 2) * shifted (total p - p i) (-σ i) :=
      logQuantile_lower_integral _ _ _ ⟨ha, hab.trans hb⟩
    simp only [W, weightedQuantiles, integral_const_mul, bottom]
    rw [show shifted 1 (-σ i) = 1 by simp [shifted], mul_one] at split
    unfold total
    linear_combination -w i * split

  let ν := ranks.map (holdings Q)
  have hν := (marginals ν).mpr (rankCouples_holdings (fun i => (hQ i).1) hr)
  refine ⟨ν, hν, fun K => ?_⟩
  obtain ⟨p, hp, heq, hmax, hmin⟩ := best K
  have hprice : basketCallPrice D w K ν = D * call opt K := by
    rw [payoff, show ν.map scale = opt from (scaled ranks).trans hrOpt]
  have least : IsLeast (basketCallPrice D w K '' lognormalLaws μ σ) (basketCallPrice D w K ν) := by
    refine ⟨⟨ν, hν, rfl⟩, ?_⟩
    rintro _ ⟨other, ho, rfl⟩
    obtain ⟨u, hu, rfl⟩ := exists_rankCouples_map (fun i => (hQ i).1)
      ((marginals other).mp ho)
    rw [hprice, payoff, scaled]
    exact mul_le_mul_of_nonneg_left
      (hmin _ (rankCouples_holdings (fun i => (hW i).1) hu)) hD.le
  have greatest : IsGreatest (lognormalCutValue D μ σ w K '' cuts n) (lognormalCutValue D μ σ w K p) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [formula K q hq, formula K p hp]
    exact mul_le_mul_of_nonneg_left (hmax q hq) hD.le
  refine ⟨p, hp, ?_, least.csInf_eq.symm, greatest.csSup_eq.symm⟩
  rw [least.csInf_eq, greatest.csSup_eq, hprice, formula K p hp, heq]

end Basket
