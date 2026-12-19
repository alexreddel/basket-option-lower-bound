import LeanProof.Proofs.CentralCoupling.Marginals.MeanCriterion

/-! The L¹ bound on the central put minimum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Basket

variable {n : ℕ}

private theorem integrable_survivalProfile (s : SurvivalProfile) : Integrable s.value uniform01 :=
  s.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem integrable_cubePut (law : ProbabilityMeasure (Cube n)) :
    Integrable (fun x => cubePut (n := n) x) (law : Measure (Cube n)) :=
  (ContinuousMap.equivBoundedOfCompact _ _ cubePut).integrable _

private theorem integrable_cubeTotal (law : ProbabilityMeasure (Cube n)) :
    Integrable (fun x => total (cubeValues x)) (law : Measure (Cube n)) := by
  have hc : Continuous fun x : Cube n => total (cubeValues x) := by
    unfold total cubeValues
    fun_prop
  exact (ContinuousMap.equivBoundedOfCompact _ _ ⟨_, hc⟩).integrable _

private theorem integral_cubeTotal_of_profiles {s : Fin n → SurvivalProfile}
    {law : ProbabilityMeasure (Cube n)}
    (hLaw : law ∈ cubeCouplings (fun i => (s i).unitLaw)) :
    (∫ x, total (cubeValues x) ∂(law : Measure (Cube n))) =
      ∑ i, ∫ x, (s i).value x ∂uniform01 := by
  change (∫ y : Cube n, ∑ i, (y i : ℝ) ∂(law : Measure (Cube n))) = _
  have hInt (i : Fin n) : Integrable (fun y : Cube n => (y i : ℝ)) (law : Measure (Cube n)) :=
    (ContinuousMap.equivBoundedOfCompact _ _
      ⟨_, continuous_subtype_val.comp (continuous_apply i)⟩).integrable _
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_cubeCoordinate_eq_integral_tail]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  exact survival_of_cubeCouplings hLaw i hx

private theorem centralError_antitone_of_survival_le (s t : Fin n → SurvivalProfile)
    (h : ∀ (i : Fin n) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 → (s i).value x ≤ (t i).value x) :
    centralError (fun i => (t i).unitLaw) ≤ centralError (fun i => (s i).unitLaw) := by
  obtain ⟨law, hLaw, hCost⟩ := exists_centralError (fun i => (s i).unitLaw)
  obtain ⟨other, hOther, hCompare⟩ := exists_cubeCoupling_put_le_of_survival_le law
    (fun i => (t i).unitLaw) (by
      intro i x hx
      rw [unitLaw_tail _ hx, survival_of_cubeCouplings hLaw i hx]
      exact h i x hx)
  exact ((centralError_le hOther).trans hCompare).trans_eq hCost

private theorem centralError_sub_le_of_survival_le (s t : Fin n → SurvivalProfile)
    (h : ∀ (i : Fin n) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 → (s i).value x ≤ (t i).value x) :
    centralError (fun i => (s i).unitLaw) - centralError (fun i => (t i).unitLaw) ≤
      ∑ i, ∫ x, (t i).value x - (s i).value x ∂uniform01 := by
  obtain ⟨law, hLaw, hCost⟩ := exists_centralError (fun i => (t i).unitLaw)
  obtain ⟨other, hOther, hCompare⟩ := exists_cubeCoupling_put_add_total_le_of_survival_ge law
    (fun i => (s i).unitLaw) (by
      intro i x hx
      rw [unitLaw_tail _ hx, survival_of_cubeCouplings hLaw i hx]
      exact h i x hx)
  rw [integral_add (integrable_cubePut other) (integrable_cubeTotal other),
    integral_add (integrable_cubePut law) (integrable_cubeTotal law), hCost,
    integral_cubeTotal_of_profiles hLaw, integral_cubeTotal_of_profiles hOther] at hCompare
  have hE := centralError_le hOther
  have hSub (i : Fin n) := integral_sub (integrable_survivalProfile (t i)) (integrable_survivalProfile (s i))
  simp_rw [hSub]
  rw [Finset.sum_sub_distrib]
  linarith

private def minProfile (s t : SurvivalProfile) : SurvivalProfile where
  value x := min (s.value x) (t.value x)
  continuousOn := s.continuousOn.inf t.continuousOn
  antitoneOn := fun _ hx _ hy hxy => min_le_min (s.antitoneOn hx hy hxy) (t.antitoneOn hx hy hxy)
  nonneg x hx := le_min (s.nonneg x hx) (t.nonneg x hx)
  le_one x hx := (min_le_left _ _).trans (s.le_one x hx)

private def maxProfile (s t : SurvivalProfile) : SurvivalProfile where
  value x := max (s.value x) (t.value x)
  continuousOn := s.continuousOn.sup t.continuousOn
  antitoneOn := fun _ hx _ hy hxy => max_le_max (s.antitoneOn hx hy hxy) (t.antitoneOn hx hy hxy)
  nonneg x hx := (s.nonneg x hx).trans (le_max_left _ _)
  le_one x hx := max_le (s.le_one x hx) (t.le_one x hx)

/-- The put minimum is one-Lipschitz in the sum of the marginal L¹ survival distances. -/
theorem abs_centralError_sub_le (s t : Fin n → SurvivalProfile) :
    |centralError (fun i => (s i).unitLaw) - centralError (fun i => (t i).unitLaw)| ≤
      ∑ i, ∫ x, |(s i).value x - (t i).value x| ∂uniform01 := by
  let lo (i : Fin n) := minProfile (s i) (t i)
  let hi (i : Fin n) := maxProfile (s i) (t i)
  have hls := centralError_antitone_of_survival_le lo s (fun _ _ _ => min_le_left _ _)
  have hlt := centralError_antitone_of_survival_le lo t (fun _ _ _ => min_le_right _ _)
  have hsh := centralError_antitone_of_survival_le s hi (fun _ _ _ => le_max_left _ _)
  have hth := centralError_antitone_of_survival_le t hi (fun _ _ _ => le_max_right _ _)
  have hBound := centralError_sub_le_of_survival_le lo hi (fun _ _ _ =>
    (min_le_left _ _).trans (le_max_left _ _))
  have hEq (i : Fin n) (x : ℝ) :
      (hi i).value x - (lo i).value x = |(s i).value x - (t i).value x| := by
    change max _ _ - min _ _ = _
    rcases le_total ((s i).value x) ((t i).value x) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  simp_rw [hEq] at hBound
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Basket
