import LeanProof.Proofs.Finance.PutCallParity
import LeanProof.Proofs.Finance.BasketPricing
import LeanProof.Proofs.Ranks.UniformRanks

/-! The three fair Bernoulli marginals from the scope section. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace Basket

def bernoulliQuantile (u : ℝ) : ℝ := if 1 / 2 < u then 1 else 0

def bernoulliThree : Family 3 := fun _ => bernoulliQuantile

private theorem bernoulliQuantile_indicator :
    bernoulliQuantile = (Ioi (1 / 2 : ℝ)).indicator (fun _ => 1) := by
  funext u
  simp [bernoulliQuantile, indicator]

theorem bernoulliThree_rankInput : rankInput bernoulliThree := by
  intro i
  change Measurable bernoulliQuantile ∧ MonotoneOn bernoulliQuantile (Ioo 0 1) ∧
    Integrable bernoulliQuantile uniform01
  refine ⟨?_, ?_, ?_⟩
  · rw [bernoulliQuantile_indicator]
    exact measurable_const.indicator measurableSet_Ioi
  · intro x _ y _ hxy
    by_cases hx : (1 / 2 : ℝ) < x
    · have hy := hx.trans_le hxy
      simp only [bernoulliQuantile, ite_eq_left hx, ite_eq_left hy, le_refl]
    · unfold bernoulliQuantile
      rw [ite_eq_right hx]
      split <;> norm_num
  · rw [bernoulliQuantile_indicator]
    exact (integrable_const _).indicator measurableSet_Ioi

private theorem bernoulli_integral (a b : ℝ) :
    (∫ u in Ioo a b, bernoulliQuantile u) = max (b - max a (1 / 2)) 0 := by
  have he : Ioi (1 / 2 : ℝ) ∩ Ioo a b = Ioo (max a (1 / 2)) b := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo, max_lt_iff]
    tauto
  rw [bernoulliQuantile_indicator, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, he, setIntegral_const,
    Measure.real, Real.volume_Ioo, smul_eq_mul, mul_one, ENNReal.toReal_ofReal']

theorem bernoulliThree_mean : meanSum bernoulliThree = 3 / 2 := by
  unfold meanSum uniform01 bernoulliThree
  norm_num [bernoulli_integral]

private theorem bernoulli_cut_algebra (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (_hs : a + b + c ≤ 1) :
    3 / 2 * (1 - (a + b + c)) ≤
      max (1 - a - max (a + b + c - a) (1 / 2)) 0 +
        max (1 - b - max (a + b + c - b) (1 / 2)) 0 +
        max (1 - c - max (a + b + c - c) (1 / 2)) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- At strike 3/2 the universal rank bound for the three Bernoulli laws is at most zero. -/
theorem bernoulliThree_objective_nonpos {p : Vec 3} (hp : feasible p) :
    cutObjective bernoulliThree (3 / 2) p ≤ 0 := by
  unfold cutObjective bernoulliThree
  simp only [show meanSum (fun _ : Fin 3 => bernoulliQuantile) = 3 / 2 from bernoulliThree_mean,
    bernoulli_integral, Fin.sum_univ_three, total]
  have h := bernoulli_cut_algebra (p 0) (p 1) (p 2) (hp.1 0) (hp.1 1) (hp.1 2)
    (by simpa only [total, Fin.sum_univ_three] using hp.2)
  linarith


/-- Every coupling of three fair Bernoulli variables costs at least 1/4 at strike 3/2. -/
theorem bernoulliThree_call_lower {law : Measure (Vec 3)} (hlaw : couples bernoulliThree law) :
    1 / 4 ≤ call law (3 / 2) := by
  let : IsProbabilityMeasure law := hlaw.1
  have hm : MeasurableSet {x : ℝ | x = 0 ∨ x = 1} :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  have hCoord (i : Fin 3) : ∀ᵐ x ∂law, x i = 0 ∨ x i = 1 := by
    have hmi : Measurable (fun x : Vec 3 => x i) := measurable_pi_apply i
    apply (ae_map_iff hmi.aemeasurable hm).1
    rw [hlaw.2 i]
    exact (ae_map_iff (bernoulliThree_rankInput i).1.aemeasurable hm).2 <|
      Eventually.of_forall fun u => by unfold bernoulliThree bernoulliQuantile; split <;> simp
  have hAbs : ∀ᵐ x ∂law, (1 / 2 : ℝ) ≤ |total x - 3 / 2| := by
    filter_upwards [ae_all_iff.mpr hCoord] with x hx
    simp only [total, Fin.sum_univ_three]
    rcases hx 0 with h₀ | h₀ <;> rcases hx 1 with h₁ | h₁ <;> rcases hx 2 with h₂ | h₂ <;>
      norm_num [h₀, h₁, h₂, abs_of_nonneg, abs_of_nonpos]
  have hInt : Integrable (fun x : Vec 3 => |total x - 3 / 2|) law :=
    ((integrable_finsetSum Finset.univ (fun i _ =>
      integrable_holding bernoulliThree_rankInput hlaw i)).sub (integrable_const _)).abs
  have hLower := integral_mono_ae (integrable_const (1 / 2 : ℝ)) hInt hAbs
  rw [integral_const, probReal_univ, one_smul,
    integral_abs_deviation bernoulliThree_rankInput hlaw, bernoulliThree_mean] at hLower
  linarith

/-- The universal lower bound can be strict without the score convexity hypothesis. -/
theorem not_simultaneous_bernoulliThree : ¬ simultaneous bernoulliThree (cutObjective bernoulliThree) := by
  rintro ⟨law, hlaw, hw⟩
  obtain ⟨p, hp, he, _, _⟩ := hw (3 / 2)
  linarith [bernoulliThree_call_lower hlaw, bernoulliThree_objective_nonpos hp]

end Basket
