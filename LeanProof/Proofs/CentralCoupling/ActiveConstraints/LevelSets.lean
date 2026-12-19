import LeanProof.Proofs.Attainment.Cuts

/-! Layer-cake integration for the original survival profiles. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Basket

/-- Length of the part of the original rank interval above the specified level. -/
def survivalLength (s : ℝ → ℝ) (v : ℝ) : ℝ := uniform01.real {x | v < s x}

/-- The area between the survival and its lower endpoint, expressed in rank levels. -/
theorem integral_survival_sub_eq_survivalLength {s : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hs : Integrable (fun x => s x - a) uniform01)
    (hlo : ∀ᵐ x ∂uniform01, a ≤ s x) (hhi : ∀ᵐ x ∂uniform01, s x ≤ b) :
    (∫ x, (s x - a) ∂uniform01) = ∫ v in a..b, survivalLength s v := by
  have hnonneg : 0 ≤ᵐ[uniform01] fun x => s x - a := hlo.mono fun x hx => sub_nonneg.mpr hx
  have heq (v : ℝ) : uniform01.real {x | v < s x - a} = survivalLength s (v + a) := by
    unfold survivalLength
    congr 1
    ext x
    change (v < s x - a) ↔ (v + a < s x)
    exact lt_sub_iff_add_lt
  rw [hs.integral_eq_integral_meas_lt hnonneg]
  simp_rw [heq]
  have htruncate : (∫ v in Ioi (0 : ℝ), survivalLength s (v + a)) =
      ∫ v in Ioc (0 : ℝ) (b - a), survivalLength s (v + a) := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      measurableSet_Ioi.nullMeasurableSet Ioc_subset_Ioi_self
    exact Filter.Eventually.of_forall fun v hv => by
      have hv' : b - a < v := by
        by_contra! hn
        exact hv.2 ⟨hv.1, hn⟩
      unfold survivalLength
      have hzero : uniform01 {x | v + a < s x} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        exact hhi.mono fun x hx => fun he => (show v + a < s x from he).not_ge (by linarith)
      simp [Measure.real, hzero]
  rw [htruncate, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hab),
    intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]


variable {n : ℕ}

private theorem sum_mul_lowerRank_swap (x y : Vec n) :
    (∑ i, x i * lowerRank y i) = ∑ i, (lowerRank x i) * y i := by
  unfold lowerRank
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), mul_sub, sub_mul,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Substitution along both moving ends of the rank intervals and collection of their velocities. -/
theorem integral_movingSurvivalLengths {R : Family n} {p dp : ℝ → Vec n} {T : ℝ}
    (hT : 0 ≤ T) (hmono : MonotoneOn p (Icc 0 T)) (hstop : total (p T) = 1)
    (hD : ∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => p s i) (dp t i) t)
    (hcD : ∀ i, ContinuousOn (fun t => dp t i) (Icc 0 T))
    (hR : ∀ i, ContinuousOn (R i) (Icc (p 0 i) (1 - lowerRank (p 0) i))) :
    (∑ i, ∫ v in p 0 i..(1 - lowerRank (p 0) i), R i v) =
      ∫ t in 0..T, ∑ i, dp t i * (R i (p t i) +
        ∑ j ∈ Finset.univ.erase i, R j (1 - lowerRank (p t) j)) := by
  let q (t : ℝ) (i : Fin n) := 1 - lowerRank (p t) i
  have heq (i : Fin n) : q T i = p T i := by
    unfold q
    rw [lowerRank_eq_total_sub, hstop]
    ring
  have hI : Icc (0 : ℝ) T = uIcc 0 T := (uIcc_of_le hT).symm
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hT' : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hple (t : ℝ) (ht : t ∈ Icc 0 T) : p 0 ≤ p t :=
    hmono h0 ht ht.1
  have hqle (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin n) : q t i ≤ q 0 i :=
    sub_le_sub_left (lowerRank_mono (hple t ht) i) 1
  have hmapsP (i : Fin n) : MapsTo (fun t => p t i) (Icc 0 T) (Icc (p 0 i) (q 0 i)) := by
    intro t ht
    refine ⟨hple t ht i, (hmono ht hT' ht.2 i).trans ?_⟩
    rw [← heq]
    exact hqle T hT' i
  have hmapsQ (i : Fin n) : MapsTo (fun t => q t i) (Icc 0 T) (Icc (p 0 i) (q 0 i)) := by
    intro t ht
    refine ⟨(hple T hT' i).trans ?_, hqle t ht i⟩
    rw [← heq]
    exact sub_le_sub_left (lowerRank_mono (hmono ht hT' ht.2) i) 1
  have hcp (i : Fin n) : ContinuousOn (fun t => p t i) (Icc 0 T) :=
    fun t ht => (hD t ht i).continuousAt.continuousWithinAt
  have hcq (i : Fin n) : ContinuousOn (fun t => q t i) (Icc 0 T) := by
    unfold q lowerRank
    exact continuousOn_const.sub (continuousOn_finsetSum (Finset.univ.erase i) (fun j _ => hcp j))
  have hcLower (i : Fin n) : ContinuousOn (fun t => R i (p t i) * dp t i) (Icc 0 T) :=
    ((hR i).comp (hcp i) (hmapsP i)).mul (hcD i)
  have hcUpper (i : Fin n) :
      ContinuousOn (fun t => R i (q t i) * lowerRank (dp t) i) (Icc 0 T) := by
    apply ((hR i).comp (hcq i) (hmapsQ i)).mul
    unfold lowerRank
    exact continuousOn_finsetSum (Finset.univ.erase i) fun j _ => hcD j
  have hLower (i : Fin n) :
      (∫ t in 0..T, R i (p t i) * dp t i) = ∫ v in p 0 i..p T i, R i v := by
    apply intervalIntegral.integral_comp_mul_deriv'
    · rw [← hI]
      exact fun t ht => hD t ht i
    · rw [← hI]
      exact hcD i
    · rw [← hI]
      exact (hR i).mono (image_subset_iff.2 (hmapsP i))
  have hUpper (i : Fin n) :
      (∫ t in 0..T, R i (q t i) * lowerRank (dp t) i) = ∫ v in p T i..q 0 i, R i v := by
    have hqD (t : ℝ) (ht : t ∈ Icc 0 T) :
        HasDerivAt (fun t => q t i) (-lowerRank (dp t) i) t := by
      unfold q lowerRank
      exact (HasDerivAt.fun_sum (u := Finset.univ.erase i) (fun j _ => hD t ht j)).const_sub 1
    have hc' : ContinuousOn (fun t => -lowerRank (dp t) i) (Icc 0 T) := by
      unfold lowerRank
      exact (continuousOn_finsetSum (Finset.univ.erase i) (fun j _ => hcD j)).neg
    have hh := intervalIntegral.integral_comp_mul_deriv'
      (fun t ht => hqD t (by rwa [hI])) (hI ▸ hc') ((hR i).mono (by
        rw [← hI]
        exact image_subset_iff.2 (hmapsQ i)))
    simp only [Function.comp_def, mul_neg, intervalIntegral.integral_neg, heq] at hh
    rw [intervalIntegral.integral_symm (p T i) (q 0 i)] at hh
    exact neg_injective hh
  have hAdd (i : Fin n) :
      (∫ v in p 0 i..p T i, R i v) + (∫ v in p T i..q 0 i, R i v) =
        ∫ v in p 0 i..q 0 i, R i v := by
    have hp := hmapsP i hT'
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact ((hR i).mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1
    · exact ((hR i).mono (Icc_subset_Icc_left hp.1)).intervalIntegrable_of_Icc hp.2
  have hflip (t : ℝ) :
      (∑ i, dp t i * (R i (p t i) + ∑ j ∈ Finset.univ.erase i, R j (q t j))) =
        ∑ i, (R i (p t i) * dp t i + R i (q t i) * lowerRank (dp t) i) := by
    simp only [mul_add, Finset.sum_add_distrib, mul_comm (dp t _) (R _ (p t _))]
    rw [sum_mul_lowerRank_swap]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  change (∑ i, ∫ v in p 0 i..q 0 i, R i v) =
    ∫ t in 0..T, ∑ i, dp t i * (R i (p t i) + ∑ j ∈ Finset.univ.erase i, R j (q t j))
  simp_rw [hflip]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i t => R i (p t i) * dp t i + R i (q t i) * lowerRank (dp t) i)
    (fun i _ => ((hcLower i).add (hcUpper i)).intervalIntegrable_of_Icc hT)]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (∫ t in 0..T, R i (p t i) * dp t i) +
        ∫ t in 0..T, R i (q t i) * lowerRank (dp t) i := by rw [hLower i, hUpper i, hAdd i]
    _ = _ := (intervalIntegral.integral_add ((hcLower i).intervalIntegrable_of_Icc hT)
      ((hcUpper i).intervalIntegrable_of_Icc hT)).symm


/-- The areas of the original level intervals rule out a strictly larger weighted
sum of lengths throughout the motion. -/
theorem not_strict_movingSurvivalLengths {R : Family n} {p dp : ℝ → Vec n} {T : ℝ}
    (hT : 0 < T) (hmono : MonotoneOn p (Icc 0 T)) (hstop : total (p T) = 1)
    (hD : ∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => p s i) (dp t i) t)
    (hcD : ∀ i, ContinuousOn (fun t => dp t i) (Icc 0 T))
    (hR : ∀ i, ContinuousOn (R i) (Icc (p 0 i) (1 - lowerRank (p 0) i)))
    (hArea : (∑ i, ∫ v in p 0 i..(1 - lowerRank (p 0) i), R i v) = 1 - total (p 0))
    (hcont : ContinuousOn (fun t => ∑ i, dp t i * (R i (p t i) +
      ∑ j ∈ Finset.univ.erase i, R j (1 - lowerRank (p t) j))) (Icc 0 T))
    (hstrict : ∀ t ∈ Ioo 0 T, total (dp t) < ∑ i, dp t i * (R i (p t i) +
      ∑ j ∈ Finset.univ.erase i, R j (1 - lowerRank (p t) j))) :
    False := by
  let G (t : ℝ) := ∑ i, dp t i * (R i (p t i) + ∑ j ∈ Finset.univ.erase i,
    R j (1 - lowerRank (p t) j))
  have hInt : (∫ t in 0..T, G t) = 1 - total (p 0) :=
    (integral_movingSurvivalLengths hT.le hmono hstop hD hcD hR).symm.trans hArea
  have hDc : ContinuousOn (fun t => total (dp t)) (Icc 0 T) :=
    continuousOn_finsetSum Finset.univ fun i _ => hcD i
  have hFund : (∫ t in 0..T, total (dp t)) = 1 - total (p 0) := by
    rw [← hstop]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hDc.intervalIntegrable_of_Icc hT.le)
    rw [uIcc_of_le hT.le]
    exact fun t ht => HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hD t ht i
  have hle : (fun t => total (dp t)) ≤ᵐ[volume.restrict (Ioc 0 T)] G := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hstrict t ht).le
  have hnonzero : (volume.restrict (Ioc 0 T)) {t | total (dp t) < G t} ≠ 0 := by
    have hsub : Ioo 0 T ⊆ {t | total (dp t) < G t} := fun t ht => hstrict t ht
    have hpos : 0 < volume (Ioo (0 : ℝ) T) := by
      rw [Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_pos.mpr hT
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [← Measure.restrict_apply_self] at hpos
    exact (hpos.trans_le (measure_mono hsub)).ne'
  have hlt := intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    hT.le (hDc.intervalIntegrable_of_Icc hT.le) (hcont.intervalIntegrable_of_Icc hT.le) hle hnonzero
  exact (hFund.trans hInt.symm).not_lt hlt

end Basket
