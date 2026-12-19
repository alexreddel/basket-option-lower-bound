import LeanProof.Proofs.Attainment.CriticalCut.CentralRanks
import LeanProof.Proofs.Ranks.RankLaws

/-! From constant-sum conditional values to middle ranks. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal

namespace Basket

theorem measure_eq_of_middle_tails {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : ℝ} (hab : a < b)
    (hm : μ univ = ν univ)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (h : ∀ t ∈ Ioo a b, μ (Ioi t) = ν (Ioi t)) : μ = ν := by
  have ha : μ (Ioi a) = ν (Ioi a) := by
    let S := {q : ℚ | (q : ℝ) ∈ Ioo a b}
    have he : (⋃ q ∈ S, Ioi (q : ℝ)) = Ioi a := by
      ext x
      simp only [mem_iUnion, mem_Ioi, S, mem_ofPred_eq, mem_Ioo]
      constructor
      · rintro ⟨q, hq, hqx⟩
        exact hq.1.trans hqx
      · intro hx
        obtain ⟨q, haq, hq⟩ := exists_rat_btwn (lt_min hab hx)
        exact ⟨q, ⟨haq, hq.trans_le (min_le_left _ _)⟩, hq.trans_le (min_le_right _ _)⟩
    have hd : DirectedOn (fun u v : ℚ => Ioi (u : ℝ) ⊆ Ioi (v : ℝ)) S := by
      intro u hu v hv
      rcases le_total u v with huv | hvu
      · exact ⟨u, hu, le_rfl, Ioi_subset_Ioi (by exact_mod_cast huv)⟩
      · exact ⟨v, hv, Ioi_subset_Ioi (by exact_mod_cast hvu), le_rfl⟩
    rw [← he, measure_biUnion_eq_iSup S.to_countable hd,
      measure_biUnion_eq_iSup S.to_countable hd]
    exact iSup_congr fun q => iSup_congr fun hq => h q hq
  have htail (t : ℝ) : μ (Ioi t) = ν (Ioi t) := by
    rcases lt_trichotomy t a with ht | rfl | ht
    · have hel {ρ : Measure ℝ} (hρ : ∀ᵐ x ∂ρ, x ∈ Icc a b) : ρ (Ioi t) = ρ univ :=
        measure_congr (hρ.mono fun _ hx => iff_of_true (ht.trans_le hx.1) trivial)
      rw [hel hμ, hel hν, hm]
    · exact ha
    · by_cases htb : t < b
      · exact h t ⟨ht, htb⟩
      · have hel {ρ : Measure ℝ} (hρ : ∀ᵐ x ∂ρ, x ∈ Icc a b) : ρ (Ioi t) = 0 :=
          measure_eq_zero_iff_ae_notMem.mpr (hρ.mono fun _ hx => not_lt.mpr (hx.2.trans (le_of_not_gt htb)))
        rw [hel hμ, hel hν]
  apply Measure.ext_of_Iic
  intro t
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), htail t, hm]

variable {n : ℕ}

private def clamp01 (y : ℝ) : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one y

private theorem clamp01_eq {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (clamp01 y : ℝ) = y := by
  simp [clamp01, projIcc_of_mem _ hy]

/-- Recover the conditional middle ranks and assign them mass equal to the
width of the middle rank intervals. Their basket is constant. -/
theorem exists_middleRank_measure {Q : Family n} {p : Vec n}
    (hQ : rankInput Q) (hSmooth : ∀ i, smoothScore (Q i ∘ Phi))
    (hl : ∀ i, lowerRank p i ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ i, 1 - p i ∈ Ioo (0 : ℝ) 1) (ht : total p < 1)
    {t : ℝ} (hcontact : ∀ i, tailLevel Q p i = t)
    (hcentral : centralConclusion (middleScore Q p)) :
    ∃ μ : Measure (RankCube n), μ univ = ENNReal.ofReal (1 - total p) ∧
      (∀ i, μ.map (rankCoord i) = volume.restrict (Ioo (lowerRank p i) (1 - p i))) ∧
      (∀ᵐ u ∂μ, total (rankHoldings Q u) = t) := by
  obtain ⟨law, hpLaw, hsupport, htail⟩ := hcentral
  let := hpLaw
  let z := middleScore Q p
  let r := 1 - total p
  have hr : 0 < r := sub_pos.mpr ht
  let R (i : Fin n) (y : ℝ) := Phi (z i (clamp01 y))
  have hR (i : Fin n) : Measurable (R i) :=
    (continuous_Phi.comp ((middleScore_properties hSmooth hl hu ht i).1.domRestrict.comp
      continuous_projIcc)).measurable
  let F (y : Vec n) : RankCube n := fun i =>
    ⟨R i (y i), Ioo_subset_Icc_self (Phi_mem_Ioo _)⟩
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    ((hR i).comp (measurable_pi_apply i)).subtype_mk
  let μ := ENNReal.ofReal r • law.map F
  have hEnd : endpoint z = p := by
    funext i
    unfold endpoint survival
    rw [Phi_neg, (middleScore_endpoints hSmooth hl hu ht i).2]
    ring
  have hgap (i : Fin n) :
      upperCut Q p i - lowerCut Q p i = t - ∑ j, lowerCut Q p j := by
    have he := hcontact i
    unfold tailLevel at he
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at he
    linarith
  have hmass : μ univ = ENNReal.ofReal r := by
    simp [μ, Measure.map_apply hF MeasurableSet.univ]
  have hfinite : IsFiniteMeasure μ := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨μ, hmass, ?_, ?_⟩
  · intro i
    let a := lowerRank p i
    let b := 1 - p i
    let ν := volume.restrict (Ioo a b)
    have hab : a < b := lowerRank_lt_upperRank ht i
    have hwidth : b - a = r := by
      dsimp [b, a, r]
      rw [lowerRank_eq_total_sub]
      ring
    have hνmass : ν univ = ENNReal.ofReal r := by
      simp [ν, Real.volume_Ioo, hwidth]
    have hνfinite : IsFiniteMeasure ν := ⟨by rw [hνmass]; exact ENNReal.ofReal_lt_top⟩
    let U (y : Vec n) := R i (y i)
    have hU : Measurable U := (hR i).comp (measurable_pi_apply i)
    have hcoord : Measurable (rankCoord i) := (continuous_rankCoord i).measurable
    have hmap : μ.map (rankCoord i) = ENNReal.ofReal r • law.map U := by
      unfold μ
      rw [Measure.map_smul _ hcoord.aemeasurable, Measure.map_map hcoord hF]
      rfl
    have hRmem (y : ℝ) : R i y ∈ Icc a b := by
      obtain ⟨he₀, he₁⟩ := middleScore_endpoints hSmooth hl hu ht i
      have hmono := (middleScore_properties hSmooth hl hu ht i).2.1
      have hy := (clamp01 y).2
      change Phi (z i 0) = a at he₀
      change Phi (z i 1) = b at he₁
      rw [← he₀, ← he₁]
      exact ⟨strictMono_Phi.monotone (hmono (left_mem_Icc.mpr zero_le_one) hy hy.1),
        strictMono_Phi.monotone (hmono hy (right_mem_Icc.mpr zero_le_one) hy.2)⟩
    refine measure_eq_of_middle_tails hab ?_ ?_ ?_ ?_
    · rw [hmap, hνmass]
      simp [Measure.map_apply hU MeasurableSet.univ]
    · rw [hmap]
      refine Measure.ae_smul_measure (p := fun x => x ∈ Icc a b) ?_ _
      exact (ae_map_iff hU.aemeasurable measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun y => hRmem (y i))
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hy => Ioo_subset_Icc_self hy
    · intro u huu
      have huv : u ∈ Ioo (0 : ℝ) 1 :=
        ⟨(hl i).1.trans huu.1, huu.2.trans (hu i).2⟩
      let d := upperCut Q p i - lowerCut Q p i
      let v := (Q i u - lowerCut Q p i) / d
      have hmono := strictMonoOn_rank_of_smooth hSmooth i
      have hd : 0 < d := sub_pos.mpr (hmono (hl i) (hu i) hab)
      have hv : v ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos (sub_pos.mpr (hmono (hl i) huv huu.1)) hd, ?_⟩
        exact (div_lt_one hd).mpr (sub_lt_sub_right (hmono huv (hu i) huu.2) _)
      have hval : Q i (Phi (z i v)) = Q i u := by
        rw [middleScore_value hSmooth hl hu ht i (Ioo_subset_Icc_self hv)]
        change lowerCut Q p i + d * ((Q i u - lowerCut Q p i) / d) = Q i u
        field_simp
        <;> ring
      have huv' : Phi (z i v) = u := hmono.injOn (Phi_mem_Ioo _) huv hval
      have hau : ∀ᵐ y ∂law, y ∈ U ⁻¹' Ioi u ↔ y ∈ {y : Vec n | v < y i} := by
        filter_upwards [hsupport] with y hy
        change u < Phi (z i (clamp01 (y i))) ↔ v < y i
        rw [clamp01_eq (hy.1 i), ← hmono.lt_iff_lt huv (Phi_mem_Ioo _),
          middleScore_value hSmooth hl hu ht i (hy.1 i)]
        change Q i u < lowerCut Q p i + d * y i ↔ (Q i u - lowerCut Q p i) / d < y i
        rw [div_lt_iff₀ hd]
        constructor <;> intro hh <;> linarith [mul_comm d (y i)]
      have hνtail : ν (Ioi u) = ENNReal.ofReal (b - u) := by
        have he : Ioi u ∩ Ioo a b = Ioo u b := by
          ext x
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, huu.1.trans h.1, h.2⟩⟩
        change (volume.restrict (Ioo a b)) (Ioi u) = _
        rw [Measure.restrict_apply measurableSet_Ioi, he, Real.volume_Ioo]
      have he : ((μ.map (rankCoord i)) (Ioi u)).toReal = (ν (Ioi u)).toReal := by
        rw [hmap, smul_apply, Measure.map_apply hU measurableSet_Ioi, measure_congr hau,
          smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le, htail i v hv, hEnd, hνtail,
          ENNReal.toReal_ofReal (sub_nonneg.mpr huu.2.le)]
        change r * ((survival z i v - p i) / r) = b - u
        rw [survival, Phi_neg, huv']
        change r * ((1 - u - p i) / r) = (1 - p i) - u
        field_simp [hr.ne']
        <;> ring
      have hh := congrArg ENNReal.ofReal he
      rwa [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  · refine Measure.ae_smul_measure (p := fun u => total (rankHoldings Q u) = t) ?_ _
    have heq : MeasurableSet {u : RankCube n | total (rankHoldings Q u) = t} :=
      measurableSet_eq_fun (Finset.measurable_fun_sum _ fun i _ =>
        (hQ i).1.comp (continuous_rankCoord i).measurable) measurable_const
    apply (ae_map_iff hF.aemeasurable heq).mpr
    filter_upwards [hsupport] with y hy
    change total (rankHoldings Q (F y)) = t
    have hval (i : Fin n) :
        rankHoldings Q (F y) i = lowerCut Q p i + (upperCut Q p i - lowerCut Q p i) * y i := by
      change Q i (Phi (z i (clamp01 (y i)))) = _
      rw [clamp01_eq (hy.1 i)]
      exact middleScore_value hSmooth hl hu ht i (hy.1 i)
    unfold total
    simp_rw [hval, hgap, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (∑ i, lowerCut Q p i) + (t - ∑ i, lowerCut Q p i) * total y = t
    rw [hy.2]
    ring

end Basket
