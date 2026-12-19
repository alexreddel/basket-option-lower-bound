import LeanProof.Proofs.CentralCoupling.StrictConstraints.Mixture
import LeanProof.Proofs.CentralCoupling.StrictConstraints.Perturbation

/-! The symmetric Taylor estimates force zero error at a slack maximum. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace Basket

variable {n : ℕ}

private theorem taylorMix_dist_le {s u v d κ t C : ℝ}
    (hu : |u - (s - t * d + t ^ 2 * (s - κ))| ≤ C * |t| ^ 3)
    (hv : |v - (s + t * d + t ^ 2 * (s - κ))| ≤ C * |t| ^ 3) :
    |s - (1 / (1 + t ^ 2) * (1 / 2 * u + (1 - 1 / 2) * v) +
      (1 - 1 / (1 + t ^ 2)) * κ)| ≤ C * |t| ^ 3 / (1 + t ^ 2) := by
  have ht : 0 < 1 + t ^ 2 := by positivity
  have he : s - (1 / (1 + t ^ 2) * (1 / 2 * u + (1 - 1 / 2) * v) +
      (1 - 1 / (1 + t ^ 2)) * κ) =
      (-((u - (s - t * d + t ^ 2 * (s - κ))) +
        (v - (s + t * d + t ^ 2 * (s - κ)))) / 2) / (1 + t ^ 2) := by
    field_simp [ht.ne']
    ring
  rw [he, abs_div, abs_div, abs_neg, abs_of_pos ht, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply div_le_div_of_nonneg_right _ ht.le
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (abs_add_le _ _).trans (by linarith)

/-- The signed score expansion, after correction to mean one, implies the
interior perturbation contradiction. -/
theorem centralError_eq_zero_of_max_of_expansion {z : Family n} (hz : centralInput z)
    (hn : 0 < n) (d : Family n) {C : ℝ} (hC : 0 ≤ C)
    (hmax : ∀ (w : Family n) (hw : centralInput w),
      centralError (fun i => (centralSurvivalProfile w hw i).unitLaw) ≤
        centralError (fun i => (centralSurvivalProfile z hz i).unitLaw))
    (hExpand : ∀ᶠ t : ℝ in 𝓝 0, ∃ (w : Family n) (_ : centralInput w),
      ∀ i x, x ∈ Icc (0 : ℝ) 1 →
        |survival w i x -
          (survival z i x - t * d i x + t ^ 2 * (survival z i x - 1 / (n : ℝ)))| ≤
            C * |t| ^ 3) :
    centralError (fun i => (centralSurvivalProfile z hz i).unitLaw) = 0 := by
  let κ := 1 / (n : ℝ)
  let hk : κ ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [κ]; positivity,
    div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)⟩
  let k : Fin n → SurvivalProfile := fun _ => constantSurvival κ hk
  apply centralError_eq_zero_of_slack_mixture (fun i => centralSurvivalProfile z hz i) k
    (centralError_constVertex hn)
  intro ε hε
  have hNeg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  have hSmall : ∀ᶠ t : ℝ in 𝓝 0, (n : ℝ) * C * t < ε := by
    have hc : Continuous (fun t : ℝ => (n : ℝ) * C * t) := by fun_prop
    exact hc.continuousAt.eventually_lt continuous_const.continuousAt (by simpa using hε)
  have hEvent := ((hExpand.and (hNeg.eventually hExpand)).and hSmall).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  obtain ⟨t, hall⟩ :=
    (hEvent.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  obtain ⟨⟨hPair, hsmall⟩, ht⟩ := hall
  obtain ⟨⟨u, hu, h₁⟩, ⟨v, hv, h₂⟩⟩ := hPair
  let a := 1 / (1 + t ^ 2)
  have htden : 0 < 1 + t ^ 2 := by positivity
  have ha : a ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by nlinarith [sq_nonneg t]) htden.le⟩
  have ha' : a < 1 := (div_lt_one htden).mpr (by nlinarith [sq_pos_of_pos ht])
  refine ⟨a, ha, centralSurvivalProfile u hu, centralSurvivalProfile v hv, ha',
    hmax u hu, hmax v hv, ?_⟩
  let s i := centralSurvivalProfile z hz i
  let b i := mixSurvival a ha (mixSurvival (1 / 2) (by norm_num)
    (centralSurvivalProfile u hu i) (centralSurvivalProfile v hv i)) (k i)
  have hPt (i : Fin n) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      |(s i).value x - (b i).value x| ≤ C * t ^ 3 / (1 + t ^ 2) := by
    have hv' := h₂ i x hx
    simp only [abs_neg, neg_sq, neg_mul, sub_neg_eq_add] at hv'
    simpa [s, b, mixSurvival, centralSurvivalProfile, k, constantSurvival, a, κ, abs_of_pos ht]
      using taylorMix_dist_le (h₁ i x hx) hv'
  have hInt (i : Fin n) : (∫ x, |(s i).value x - (b i).value x| ∂uniform01) ≤
      C * t ^ 3 / (1 + t ^ 2) := by
    have hf : Integrable (fun x => |(s i).value x - (b i).value x|) uniform01 :=
      (((s i).continuousOn.sub (b i).continuousOn).abs.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    simpa using integral_mono_ae hf (integrable_const (C * t ^ 3 / (1 + t ^ 2)))
      (ae_rank_mem.mono (fun x hx => hPt i x (Ioo_subset_Icc_self hx)))
  change (∑ i, ∫ x, |(s i).value x - (b i).value x| ∂uniform01) ≤ ε * (1 - a)
  calc
    _ ≤ ∑ _ : Fin n, C * t ^ 3 / (1 + t ^ 2) := Finset.sum_le_sum fun i _ => hInt i
    _ = ((n : ℝ) * C * t) * (1 - a) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [a]
      field_simp [htden.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (sub_nonneg.mpr ha.2)

end Basket
