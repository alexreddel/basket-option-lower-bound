import LeanProof.Proofs.CentralCoupling.Marginals.Lipschitz
import LeanProof.Proofs.Attainment.CriticalCut.CentralLaw

/-! Convex mixing of survival profiles. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace Basket

private theorem unitLaw_ext_tail (μ ν : ProbabilityMeasure unitInterval)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1,
      (μ : Measure unitInterval).real {y | x < (y : ℝ)} =
      (ν : Measure unitInterval).real {y | x < (y : ℝ)}) : μ = ν := by
  let f : unitInterval → ℝ := Subtype.val
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe measurableSet_Icc
  have he : Measure.map f (μ : Measure unitInterval) = Measure.map f (ν : Measure unitInterval) := by
    apply measure_eq_of_middle_tails zero_lt_one (by simp)
    · exact (ae_map_iff hf.measurable.aemeasurable measurableSet_Icc).2
        (Eventually.of_forall fun y => y.property)
    · exact (ae_map_iff hf.measurable.aemeasurable measurableSet_Icc).2
        (Eventually.of_forall fun y => y.property)
    · intro x hx
      rw [Measure.map_apply hf.measurable measurableSet_Ioi,
        Measure.map_apply hf.measurable measurableSet_Ioi]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h x hx)
  exact Subtype.ext (hf.map_injective he)

def mixSurvival (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (s t : SurvivalProfile) :
    SurvivalProfile where
  value x := a * s.value x + (1 - a) * t.value x
  continuousOn := (s.continuousOn.const_mul _).add (t.continuousOn.const_mul _)
  antitoneOn := fun _ hx _ hy hxy =>
    add_le_add (mul_le_mul_of_nonneg_left (s.antitoneOn hx hy hxy) ha.1)
      (mul_le_mul_of_nonneg_left (t.antitoneOn hx hy hxy) (sub_nonneg.mpr ha.2))
  nonneg := fun x hx => add_nonneg (mul_nonneg ha.1 (s.nonneg x hx))
    (mul_nonneg (sub_nonneg.mpr ha.2) (t.nonneg x hx))
  le_one := fun x hx => by
    have h₁ := mul_le_mul_of_nonneg_left (s.le_one x hx) ha.1
    have h₂ := mul_le_mul_of_nonneg_left (t.le_one x hx) (sub_nonneg.mpr ha.2)
    linarith

theorem unitLaw_mixSurvival (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (s t : SurvivalProfile) :
    (mixSurvival a ha s t).unitLaw = probabilityMix a ha s.unitLaw t.unitLaw := by
  apply unitLaw_ext_tail
  intro x hx
  rw [unitLaw_tail _ hx]
  change _ = ((ENNReal.ofReal a • (s.unitLaw : Measure unitInterval) +
    ENNReal.ofReal (1 - a) • (t.unitLaw : Measure unitInterval)) {y | x < (y : ℝ)}).toReal
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]
  exact congrArg₂ (fun x y => a * x + (1 - a) * y)
    (unitLaw_tail s hx).symm (unitLaw_tail t hx).symm

theorem centralError_mixSurvival_le {n : ℕ} (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (s t : Fin n → SurvivalProfile) :
    centralError (fun i => (mixSurvival a ha (s i) (t i)).unitLaw) ≤
      a * centralError (fun i => (s i).unitLaw) + (1 - a) * centralError (fun i => (t i).unitLaw) := by
  simp_rw [unitLaw_mixSurvival]
  exact centralError_probabilityMix_le _ _ a ha

def constantSurvival (κ : ℝ) (hκ : κ ∈ Icc (0 : ℝ) 1) : SurvivalProfile where
  value := fun _ => κ
  continuousOn := continuousOn_const
  antitoneOn := fun _ _ _ _ _ => le_rfl
  nonneg := fun _ _ => hκ.1
  le_one := fun _ _ => hκ.2

theorem centralError_constVertex {n : ℕ} (hn : 0 < n) :
    centralError (fun _ : Fin n =>
      (constantSurvival (1 / (n : ℝ)) ⟨by positivity, by
        exact div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)⟩).unitLaw) = 0 := by
  let κ := 1 / (n : ℝ)
  let hκ : κ ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [κ]; positivity,
    div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)⟩
  let p : Vec n := fun _ => κ
  have hP : total p = 1 := by
    unfold total
    simp only [p, κ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  have hp : feasible p := ⟨fun _ => hκ.1, hP.le⟩
  let base : ProbabilityMeasure (Cube n) := ⟨Measure.dirac 0, inferInstance⟩
  let law := vertexMixture p hp base
  have hMarg : law ∈ cubeCouplings (fun _ => (constantSurvival κ hκ).unitLaw) := by
    intro i
    apply unitLaw_ext_tail
    intro x hx
    have hm : MeasurableSet {y : unitInterval | x < (y : ℝ)} :=
      measurableSet_lt measurable_const measurable_subtype_coe
    rw [unitLaw_tail _ hx, Measure.real, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_pi_apply i) hm]
    have h := vertexMixture_tail p hp base i hx
    rw [hP, sub_self, zero_mul, add_zero] at h
    exact h
  have h := centralError_le hMarg
  rw [show (∫ y, cubePut y ∂(law : Measure (Cube n))) = 0 by
    rw [vertexMixture_put, hP, sub_self, zero_mul]] at h
  exact h.antisymm (centralError_nonneg _)

/-- A symmetric admissible pair whose corrected mean profile approximates the
original profile at order strictly better than two rules out positive cost. -/
theorem centralError_eq_zero_of_slack_mixture {n : ℕ}
    (s k : Fin n → SurvivalProfile)
    (hZero : centralError (fun i => (k i).unitLaw) = 0)
    (hApprox : ∀ ε > 0, ∃ (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
        (plus minus : Fin n → SurvivalProfile), a < 1 ∧
      centralError (fun i => (plus i).unitLaw) ≤ centralError (fun i => (s i).unitLaw) ∧
      centralError (fun i => (minus i).unitLaw) ≤ centralError (fun i => (s i).unitLaw) ∧
      (∑ i, ∫ x, |(s i).value x -
        (mixSurvival a ha (mixSurvival (1 / 2) (by norm_num) (plus i) (minus i)) (k i)).value x|
          ∂uniform01) ≤ ε * (1 - a)) :
    centralError (fun i => (s i).unitLaw) = 0 := by
  let E := centralError (fun i => (s i).unitLaw)
  have hE : 0 ≤ E := centralError_nonneg _
  by_contra! he
  have he' : 0 < E := lt_of_le_of_ne hE (Ne.symm he)
  obtain ⟨a, ha, plus, minus, ha', hPlus, hMinus, hDist⟩ :=
    hApprox (E / 2) (by positivity)
  let s' i := mixSurvival (1 / 2) (by norm_num) (plus i) (minus i)
  have hE' : centralError (fun i => (s' i).unitLaw) ≤ E := by
    have hh := centralError_mixSurvival_le (1 / 2) (by norm_num) plus minus
    change centralError (fun i => (s' i).unitLaw) ≤ _
    linarith
  let s'' i := mixSurvival a ha (s' i) (k i)
  have hE'' : centralError (fun i => (s'' i).unitLaw) ≤ a * E := by
    have hh := centralError_mixSurvival_le a ha s' k
    rw [hZero, mul_zero, add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hE' ha.1)
  have hdiff := (abs_centralError_sub_le s s'').trans hDist
  have hneg : 0 < E * (1 - a) := mul_pos he' (sub_pos.mpr ha')
  have hone := (le_abs_self (E - centralError (fun i => (s'' i).unitLaw))).trans hdiff
  linarith

end Basket
