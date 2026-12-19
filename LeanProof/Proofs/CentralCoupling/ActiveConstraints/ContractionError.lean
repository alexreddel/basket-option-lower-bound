import LeanProof.Proofs.CentralCoupling.ActiveConstraints.Contraction

/-! The survival discrepancy after contraction has smaller order than its width. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

def contractionTailFormula (z : Family n) (c : Cube n) (t : ℝ)
    (law : ProbabilityMeasure (Cube n)) : Prop :=
  ∀ i x, x ∈ Ioo (0 : ℝ) 1 →
    (x < contractAt c t i 0 → cubeTail law i x =
      1 - (total (endpoint (contractedScore z c t)) - endpoint (contractedScore z c t) i)) ∧
    (x ∈ Ioo (contractAt c t i 0) (contractAt c t i 1) → cubeTail law i x = survival z i x) ∧
    (contractAt c t i 1 < x → cubeTail law i x = endpoint (contractedScore z c t) i)

def contractionTailDist (z : Family n) (law : ProbabilityMeasure (Cube n)) : ℝ :=
  ∑ i, ∫ x, |cubeTail law i x - survival z i x| ∂uniform01

private theorem uniform01_real_Ioo_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniform01.real (Ioo a b) = b - a := by
  rw [measureReal_def, uniform01, Measure.restrict_eq_self _ (Ioo_subset_Ioo ha hb),
    ← measureReal_def, Real.volume_real_Ioo_of_le hab]

theorem eventually_contractionTailDist_le {z : Family n} (hz : centralInput z)
    (hn : 0 < n) {c : Cube n}
    (hc : ∀ i, survival z i 0 + (total (endpoint z) - endpoint z i) < 1 → (c i : ℝ) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 ∧
      ∀ law : ProbabilityMeasure (Cube n), contractionTailFormula z c t law →
        contractionTailDist z law ≤ ε * t := by
  let N : ℝ := n
  have hN : 0 < N := by dsimp [N]; positivity
  let σ := ε / (2 * N * (N + 2))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have huc (i : Fin n) := isCompact_Icc.uniformContinuousOn_of_continuous
    (continuousOn_survival hz i)
  choose δ hδ hδ' using fun i => (Metric.uniformContinuousOn_iff.mp (huc i)) σ hσ
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, t < δ i :=
    Filter.eventually_all.2 fun i => nhdsWithin_le_nhds (gt_mem_nhds (hδ i))
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [ht₀, ht₁, hnear] with t ht₀ ht₁ hnear
  refine ⟨⟨ht₀, ht₁⟩, ?_⟩
  intro law hT
  let p := endpoint z
  let p' := endpoint (contractedScore z c t)
  have hc₀ (i : Fin n) : 0 ≤ contractAt c t i 0 := by
    simpa [contractAt] using mul_nonneg ht₀.le (c i).prop.1
  have hc₀' (i : Fin n) : contractAt c t i 0 ≤ t := by
    simpa [contractAt] using mul_le_of_le_one_right ht₀.le (c i).prop.2
  have hc₁ (i : Fin n) : 1 - t ≤ contractAt c t i 1 := by
    simpa [contractAt] using add_le_add_left
      (mul_nonneg ht₀.le (c i).prop.1) (1 - t)
  have hc₁' (i : Fin n) : contractAt c t i 1 ≤ 1 := by
    have h := hc₀' i
    simp only [contractAt, mul_one, mul_zero, add_zero] at h ⊢
    linarith
  have hpend (i : Fin n) : |p' i - p i| ≤ σ := by
    have hdist : dist (contractAt c t i 1) (1 : ℝ) < δ i := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hc₁ i, hnear i], by linarith [hc₁' i, hδ i]⟩
    have h := hδ' i _ ⟨by linarith [hc₁ i], hc₁' i⟩ _ unitInterval.one_mem hdist
    exact (show |p' i - p i| < σ from (Real.dist_eq _ _).symm ▸ h).le
  have hpsum : |total p' - total p| ≤ N * σ := by
    unfold total
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |p' i - p i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, σ := Finset.sum_le_sum fun i _ => hpend i
      _ = _ := by simp [N, nsmul_eq_mul]
  let B := (N + 2) * σ
  let E := Ioo (0 : ℝ) t ∪ Ioo (1 - t) 1
  have hE : MeasurableSet E := measurableSet_Ioo.union measurableSet_Ioo
  have hEmass : uniform01.real E ≤ 2 * t := by
    refine (measureReal_union_le _ _).trans ?_
    rw [uniform01_real_Ioo_sub le_rfl ht₀.le ht₁.le,
      uniform01_real_Ioo_sub (sub_nonneg.mpr ht₁.le) (by linarith) le_rfl]
    linarith
  have hB : 0 ≤ B := mul_nonneg (by linarith) hσ.le
  have htest (i : Fin n) :
      (∫ x, |cubeTail law i x - survival z i x| ∂uniform01) ≤ B * (2 * t) := by
    have hi : Integrable (survival z i) uniform01 :=
      (continuousOn_survival hz i).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hbound : ∀ᵐ x ∂uniform01,
        |cubeTail law i x - survival z i x| ≤ E.indicator (fun _ => B) x := by
      let : NullSingletonClass uniform01 := by unfold uniform01; infer_instance
      filter_upwards [ae_rank_mem, uniform01.ae_ne (contractAt c t i 0),
        uniform01.ae_ne (contractAt c t i 1)] with x hx hxa hxb
      rcases lt_or_gt_of_ne hxa with hleft | hleft
      · have hex : x ∈ E := Or.inl ⟨hx.1, hleft.trans_le (hc₀' i)⟩
        have hnot : ¬ survival z i 0 + (total p - p i) < 1 := by
          intro h
          have hc' := hc i h
          have hzero : contractAt c t i 0 = 0 := by simp [contractAt, hc']
          exact hx.1.not_gt (hzero ▸ hleft)
        have hact : survival z i 0 = 1 - (total p - p i) := by
          have hle := hz.2.2.1 i
          change survival z i 0 + (total p - p i) ≤ 1 at hle
          linarith [le_of_not_gt hnot]
        have hdist : dist (0 : ℝ) x < δ i := by
          rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hx.1.le]
          exact hleft.trans_le (hc₀' i) |>.trans (hnear i)
        have hs := hδ' i 0 unitInterval.zero_mem x (Ioo_subset_Icc_self hx) hdist
        rw [Real.dist_eq] at hs
        have hconst : |(1 - (total p' - p' i)) - (1 - (total p - p i))| ≤ (N + 1) * σ := by
          rw [show (1 - (total p' - p' i)) - (1 - (total p - p i)) =
            -(total p' - total p) + (p' i - p i) by ring]
          exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hpsum, hpend i])
        rw [indicator_of_mem hex, (hT i x hx).1 hleft]
        exact (abs_sub_le _ (survival z i 0) _).trans (by
          change |(1 - (total p' - p' i)) - survival z i 0| +
            |survival z i 0 - survival z i x| ≤ B
          conv_lhs => arg 1; rw [hact]
          dsimp [B]
          linarith [hconst, hs.le])
      · rcases lt_or_gt_of_ne hxb with hright | hright
        · rw [(hT i x hx).2.1 ⟨hleft, hright⟩, sub_self, abs_zero]
          exact indicator_nonneg (fun _ _ => hB) _
        · have hex : x ∈ E := Or.inr ⟨(hc₁ i).trans_lt hright, hx.2⟩
          have hdist : dist (contractAt c t i 1) x < δ i := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hright.le)]
            linarith [hc₁ i, hx.2, hnear i]
          have hs := hδ' i _ ⟨by linarith [hc₁ i], hc₁' i⟩ x
            (Ioo_subset_Icc_self hx) hdist
          rw [Real.dist_eq] at hs
          rw [indicator_of_mem hex, (hT i x hx).2.2 hright]
          change |survival z i (contractAt c t i 1) - survival z i x| ≤ B
          exact hs.le.trans (by dsimp [B]; nlinarith)
    have h := integral_mono_ae ((integrable_cubeTail law i).sub hi).abs
      ((integrable_const B).indicator hE) hbound
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul] at h
    exact h.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hEmass hB)
  unfold contractionTailDist
  calc
    _ ≤ ∑ _ : Fin n, B * (2 * t) := Finset.sum_le_sum fun i _ => htest i
    _ = ε * t := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change N * ((N + 2) * (ε / (2 * N * (N + 2))) * (2 * t)) = ε * t
      field_simp [hN.ne', show N + 2 ≠ 0 by linarith]
      <;> ring

end Basket
