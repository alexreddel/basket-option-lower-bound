import LeanProof.Proofs.CentralCoupling.Marginals.TailComparison
import LeanProof.Proofs.CentralCoupling.MeanCorrection
import LeanProof.Proofs.CentralCoupling.Marginals.Lipschitz

/-! Contract the conditional coordinates and keep vertex masses in place. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace Basket

variable {n : ℕ}

def contractedScore (z : Family n) (c : Cube n) (t : ℝ) : Family n :=
  fun i x => z i (t * (c i : ℝ) + (1 - t) * x)

def ContractOpening (z : Family n) (c : Cube n) : Prop :=
  total (cubeValues c) = 1 ∧
  (∀ i, survival z i 0 + (total (endpoint z) - endpoint z i) < 1 → (c i : ℝ) = 0) ∧
  ∃ δ > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, δ * t ≤
    1 - survival (contractedScore z c t) i 0 -
      (total (endpoint (contractedScore z c t)) - endpoint (contractedScore z c t) i)

def contractAt (c : Cube n) (t : ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  t * (c i : ℝ) + (1 - t) * x

private theorem contractAt_mono {c : Cube n} {t : ℝ} (ht : t ≤ 1) (i : Fin n) :
    Monotone (contractAt c t i) := fun _ _ h =>
  add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht)) _

theorem contractAt_mem {c : Cube n} {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (i : Fin n) (hx : x ∈ Icc (0 : ℝ) 1) : contractAt c t i x ∈ Icc (0 : ℝ) 1 := by
  have h₀ := mul_nonneg ht.1 (c i).prop.1
  have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) hx.1
  have h₂ := mul_le_mul_of_nonneg_left (c i).prop.2 ht.1
  have h₃ := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2)
  constructor <;> dsimp [contractAt] <;> linarith

theorem contractedScore_shape {z : Family n}
    (hz : ∀ i, ContinuousOn (z i) (Icc (0 : ℝ) 1) ∧ MonotoneOn (z i) (Icc (0 : ℝ) 1) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (z i)) (c : Cube n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (i : Fin n) :
    ContinuousOn (contractedScore z c t i) (Icc (0 : ℝ) 1) ∧
    MonotoneOn (contractedScore z c t i) (Icc (0 : ℝ) 1) ∧
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (contractedScore z c t i) := by
  have hm : MapsTo (contractAt c t i) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    fun _ => contractAt_mem ht i
  have hc : Continuous (contractAt c t i) := by unfold contractAt; fun_prop
  refine ⟨(hz i).1.comp hc.continuousOn hm,
    fun _ hx _ hy hxy => (hz i).2.1 (hm hx) (hm hy) (contractAt_mono ht.2 i hxy), ?_⟩
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have h := (hz i).2.2.2 (hm hx) (hm hy) ha hb hab
  change a • z i (contractAt c t i x) + b • z i (contractAt c t i y) ≤
    z i (contractAt c t i (a • x + b • y))
  rw [show contractAt c t i (a • x + b • y) =
      a • contractAt c t i x + b • contractAt c t i y by
        simp only [contractAt, smul_eq_mul]
        linear_combination -(t * (c i : ℝ)) * hab]
  exact h

/-- Use the unconditional survival of a score before its mean is corrected. -/
def scoreProfile {z : Family n}
    (hz : ∀ i, ContinuousOn (z i) (Icc (0 : ℝ) 1) ∧ MonotoneOn (z i) (Icc (0 : ℝ) 1))
    (i : Fin n) : SurvivalProfile where
  value := survival z i
  continuousOn := continuous_Phi.comp_continuousOn (hz i).1.neg
  antitoneOn := fun _ hx _ hy hxy =>
    strictMono_Phi.monotone (neg_le_neg ((hz i).2 hx hy hxy))
  nonneg _ _ := (Phi_pos _).le
  le_one _ _ := (Phi_lt_one _).le

private def conditionalScoreProfile {z : Family n}
    (hz : ∀ i, ContinuousOn (z i) (Icc (0 : ℝ) 1) ∧ MonotoneOn (z i) (Icc (0 : ℝ) 1))
    (hP : total (endpoint z) < 1)
    (hS : ∀ i, survival z i 0 + (total (endpoint z) - endpoint z i) ≤ 1)
    (i : Fin n) : SurvivalProfile where
  value x := (survival z i x - endpoint z i) / (1 - total (endpoint z))
  continuousOn := ((scoreProfile hz i).continuousOn.sub continuousOn_const).div_const _
  antitoneOn := fun _ hx _ hy hxy =>
    div_le_div_of_nonneg_right
      (sub_le_sub_right ((scoreProfile hz i).antitoneOn hx hy hxy) _) (sub_pos.mpr hP).le
  nonneg := fun x hx =>
    div_nonneg (sub_nonneg.mpr ((scoreProfile hz i).antitoneOn hx unitInterval.one_mem hx.2))
      (sub_pos.mpr hP).le
  le_one := by
    intro x hx
    refine (div_le_one (sub_pos.mpr hP)).mpr ?_
    have h := (scoreProfile hz i).antitoneOn unitInterval.zero_mem hx hx.1
    change survival z i x ≤ survival z i 0 at h
    linarith [hS i]

private theorem scoreProfile_decompose {z : Family n}
    (hz : ∀ i, ContinuousOn (z i) (Icc (0 : ℝ) 1) ∧ MonotoneOn (z i) (Icc (0 : ℝ) 1))
    (hP : total (endpoint z) < 1)
    (hS : ∀ i, survival z i 0 + (total (endpoint z) - endpoint z i) ≤ 1) :
    centralError (fun i => (scoreProfile hz i).unitLaw) =
      (1 - total (endpoint z)) * centralError (fun i => (conditionalScoreProfile hz hP hS i).unitLaw) := by
  have hp : feasible (endpoint z) := ⟨fun i => (Phi_pos _).le, hP.le⟩
  apply centralError_decompose _ _ _ hp hP (fun _ => rfl)
  intro i x _
  change survival z i x = endpoint z i +
    (1 - total (endpoint z)) * ((survival z i x - endpoint z i) / (1 - total (endpoint z)))
  rw [mul_div_cancel₀ _ (sub_pos.mpr hP).ne']
  ring

private theorem mapped_contraction_tail (law : ProbabilityMeasure (Cube n)) (c : Cube n)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Fin n) {x : ℝ}
    (hx : x ∈ Ioo (contractAt c t i 0) (contractAt c t i 1)) :
    cubeTail (law.map (contractCoordinates c t (Ioo_subset_Icc_self ht))) i x =
      cubeTail law i ((x - t * (c i : ℝ)) / (1 - t)) := by
  have h := (continuous_contractCoordinates c t (Ioo_subset_Icc_self ht)).measurable
  have hA : MeasurableSet {y : Cube n | x < (y i : ℝ)} :=
    measurableSet_lt measurable_const (continuous_subtype_val.comp (continuous_apply i)).measurable
  unfold cubeTail
  rw [ProbabilityMeasure.toMeasure_map, measureReal_def, Measure.map_apply h hA]
  have he : contractCoordinates c t (Ioo_subset_Icc_self ht) ⁻¹' {y : Cube n | x < (y i : ℝ)} =
      {y : Cube n | (x - t * (c i : ℝ)) / (1 - t) < (y i : ℝ)} := by
    ext y
    change x < t * (c i : ℝ) + (1 - t) * (y i : ℝ) ↔
      (x - t * (c i : ℝ)) / (1 - t) < (y i : ℝ)
    rw [div_lt_iff₀ (sub_pos.mpr ht.2)]
    constructor <;> intro h' <;> linarith [mul_comm (1 - t) (y i : ℝ)]
  rw [he]
  rfl

private theorem cubeTail_contract_low (law : ProbabilityMeasure (Cube n)) (c : Cube n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin n) {x : ℝ}
    (hx : x < contractAt c t i 0) :
    cubeTail (law.map (contractCoordinates c t ht)) i x = 1 := by
  have hA : MeasurableSet {y : Cube n | x < (y i : ℝ)} :=
    measurableSet_lt measurable_const (continuous_subtype_val.comp (continuous_apply i)).measurable
  unfold cubeTail
  rw [ProbabilityMeasure.toMeasure_map, measureReal_def,
    Measure.map_apply (continuous_contractCoordinates c t ht).measurable hA]
  have he : contractCoordinates c t ht ⁻¹' {y : Cube n | x < (y i : ℝ)} = univ :=
    eq_univ_of_forall fun y => hx.trans_le (contractAt_mono ht.2 i (y i).prop.1)
  rw [he, measure_univ, ENNReal.toReal_one]

private theorem cubeTail_contract_high (law : ProbabilityMeasure (Cube n)) (c : Cube n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin n) {x : ℝ}
    (hx : contractAt c t i 1 < x) :
    cubeTail (law.map (contractCoordinates c t ht)) i x = 0 := by
  have hA : MeasurableSet {y : Cube n | x < (y i : ℝ)} :=
    measurableSet_lt measurable_const (continuous_subtype_val.comp (continuous_apply i)).measurable
  unfold cubeTail
  rw [ProbabilityMeasure.toMeasure_map, measureReal_def,
    Measure.map_apply (continuous_contractCoordinates c t ht).measurable hA]
  have he : contractCoordinates c t ht ⁻¹' {y : Cube n | x < (y i : ℝ)} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun y =>
      not_lt.mpr ((contractAt_mono ht.2 i (y i).prop.2).trans hx.le)
  rw [he, measure_empty, ENNReal.toReal_zero]

private def cubeMean (law : ProbabilityMeasure (Cube n)) : ℝ :=
  ∫ y, total (cubeValues y) ∂(law : Measure (Cube n))

private theorem continuous_total_cubeValues :
    Continuous (fun y : Cube n => total (cubeValues y)) := by
  unfold total cubeValues
  fun_prop

private theorem integrable_cubeMean (law : ProbabilityMeasure (Cube n)) :
    Integrable (fun y => total (cubeValues y)) (law : Measure (Cube n)) :=
  (ContinuousMap.equivBoundedOfCompact _ _
    ⟨_, continuous_total_cubeValues⟩).integrable _

private theorem vertexMixture_mean (p : Vec n) (hp : feasible p)
    (law : ProbabilityMeasure (Cube n)) :
    cubeMean (vertexMixture p hp law) = total p + (1 - total p) * cubeMean law := by
  have hd (i : Fin n) :
      Integrable (fun y : Cube n => total (cubeValues y))
        (ENNReal.ofReal (p i) • Measure.dirac (cubeVertex i)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (∫ y, total (cubeValues y) ∂((∑ i, ENNReal.ofReal (p i) • Measure.dirac (cubeVertex i)) +
    ENNReal.ofReal (1 - total p) • (law : Measure (Cube n)))) = _
  rw [integral_add_measure (integrable_finsetSum_measure.mpr fun i _ => hd i)
    ((integrable_cubeMean law).smul_measure ENNReal.ofReal_ne_top),
    integral_finsetSum_measure (fun i _ => hd i)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (hp.1 _),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), smul_eq_mul,
    integral_dirac, total_cubeVertex, mul_one]
  rfl

private theorem cubeMean_contract (law : ProbabilityMeasure (Cube n)) {c : Cube n}
    (hc : total (cubeValues c) = 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    cubeMean (law.map (contractCoordinates c t ht)) = t + (1 - t) * cubeMean law := by
  unfold cubeMean
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_contractCoordinates c t ht).measurable.aemeasurable
      continuous_total_cubeValues.aestronglyMeasurable]
  have h (y : Cube n) : total (cubeValues (contractCoordinates c t ht y)) =
      t + (1 - t) * total (cubeValues y) := by
    change (∑ i, (t * (c i : ℝ) + (1 - t) * (y i : ℝ))) =
      t + (1 - t) * (∑ i, (y i : ℝ))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change t * total (cubeValues c) + _ = _
    rw [hc, mul_one]
  simp_rw [h]
  rw [integral_add (integrable_const t) ((integrable_cubeMean law).const_mul (1 - t)),
    integral_const, integral_const_mul, probReal_univ, one_smul]

/-- A transported conditional optimizer has the three survival formulas
from H and the required cost. -/
theorem exists_contracted_mixture {z : Family n}
    (hz : ∀ i, ContinuousOn (z i) (Icc (0 : ℝ) 1) ∧ MonotoneOn (z i) (Icc (0 : ℝ) 1) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (z i))
    {c : Cube n} (hc : total (cubeValues c) = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hP : total (endpoint (contractedScore z c t)) < 1)
    (hS : ∀ i, survival (contractedScore z c t) i 0 +
      (total (endpoint (contractedScore z c t)) - endpoint (contractedScore z c t) i) ≤ 1) :
    let zp := contractedScore z c t
    let cp (i : Fin n) :
        ContinuousOn (zp i) (Icc (0 : ℝ) 1) ∧ MonotoneOn (zp i) (Icc (0 : ℝ) 1) :=
      ⟨(contractedScore_shape hz c (Ioo_subset_Icc_self ht) i).1,
        (contractedScore_shape hz c (Ioo_subset_Icc_self ht) i).2.1⟩
    ∃ law : ProbabilityMeasure (Cube n),
      (∫ y, cubePut y ∂(law : Measure (Cube n))) =
        (1 - t) * centralError (fun i => (scoreProfile (z := zp) cp i).unitLaw) ∧
      (∫ y, total (cubeValues y) ∂(law : Measure (Cube n))) =
        t + (1 - t) * shiftedSurvivalMean zp 0 ∧
      (∀ i x, x ∈ Ioo (0 : ℝ) 1 →
        (x < contractAt c t i 0 → cubeTail law i x = 1 - (total (endpoint zp) - endpoint zp i)) ∧
        (x ∈ Ioo (contractAt c t i 0) (contractAt c t i 1) → cubeTail law i x = survival z i x) ∧
        (contractAt c t i 1 < x → cubeTail law i x = endpoint zp i)) := by
  dsimp only
  let zp := contractedScore z c t
  let cp (i : Fin n) :
      ContinuousOn (zp i) (Icc (0 : ℝ) 1) ∧ MonotoneOn (zp i) (Icc (0 : ℝ) 1) :=
    ⟨(contractedScore_shape hz c (Ioo_subset_Icc_self ht) i).1,
      (contractedScore_shape hz c (Ioo_subset_Icc_self ht) i).2.1⟩
  let p := endpoint zp
  let r := 1 - total p
  have hp : feasible p := ⟨fun i => (Phi_pos _).le, hP.le⟩
  obtain ⟨conditional, hco, hcost⟩ := exists_centralError
    (fun i => (conditionalScoreProfile (z := zp) cp hP hS i).unitLaw)
  let pushed := conditional.map (contractCoordinates c t (Ioo_subset_Icc_self ht))
  let law := vertexMixture p hp pushed
  refine ⟨law, ?_, ?_, ?_⟩
  · rw [scoreProfile_decompose cp hP hS, ← hcost, ← vertexMixture_put p hp conditional]
    exact vertexMixture_contract_put p hp conditional hc t (Ioo_subset_Icc_self ht)
  · let orig := vertexMixture p hp conditional
    have hs (i : Fin n) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
        cubeTail orig i x = survival zp i x := by
      change (orig : Measure (Cube n)).real {y | x < (y i : ℝ)} = _
      rw [vertexMixture_tail p hp conditional i hx, survival_of_cubeCouplings hco i hx]
      change p i + r * ((survival zp i x - p i) / r) = _
      rw [mul_div_cancel₀ _ (sub_pos.mpr hP).ne']
      ring
    have hmean : cubeMean orig = shiftedSurvivalMean zp 0 := by
      unfold cubeMean shiftedSurvivalMean
      rw [integral_cubeTotal_eq_cubeTail]
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [ae_rank_mem] with x hx
      simpa only [survival, add_zero] using hs i x hx
    change cubeMean law = t + (1 - t) * shiftedSurvivalMean zp 0
    rw [← hmean]
    change cubeMean (vertexMixture p hp pushed) =
      t + (1 - t) * cubeMean (vertexMixture p hp conditional)
    rw [vertexMixture_mean, vertexMixture_mean, cubeMean_contract conditional hc]
    ring
  · intro i x hx
    have he : cubeTail law i x = p i + r * cubeTail pushed i x :=
      vertexMixture_tail p hp pushed i hx
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [he, cubeTail_contract_low _ _ (Ioo_subset_Icc_self ht) i h, mul_one]
      dsimp [r, p, zp]
      ring
    · let w := (x - t * (c i : ℝ)) / (1 - t)
      have hw : w ∈ Ioo (0 : ℝ) 1 := by
        dsimp only [contractAt] at h
        exact ⟨div_pos (by linarith [h.1]) (sub_pos.mpr ht.2),
          (div_lt_one (sub_pos.mpr ht.2)).mpr (by linarith [h.2])⟩
      have hcTail : cubeTail conditional i w =
          (survival zp i w - p i) / r :=
        survival_of_cubeCouplings hco i hw
      rw [he, mapped_contraction_tail conditional c ht i h]
      change p i + r * cubeTail conditional i w = _
      rw [hcTail, mul_div_cancel₀ _ (sub_pos.mpr hP).ne',
        show p i + (survival zp i w - p i) = survival zp i w by ring]
      have heq : t * (c i : ℝ) + (1 - t) * w = x := by
        dsimp [w]
        field_simp [sub_ne_zero.mpr ht.2.ne']
        <;> ring
      simp only [zp, survival, contractedScore, heq]
    · rw [he, cubeTail_contract_high _ _ (Ioo_subset_Icc_self ht) i h, mul_zero, add_zero]

end Basket
