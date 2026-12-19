import LeanProof.Definitions

/-! Rank laws on the compact cube, and stability of their payoff integrals. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace Basket

abbrev RankCube (n : ℕ) := Fin n → Icc (0 : ℝ) 1

def rankCoord {n : ℕ} (i : Fin n) (u : RankCube n) : ℝ := u i

theorem continuous_rankCoord {n : ℕ} (i : Fin n) : Continuous (rankCoord i) :=
  continuous_subtype_val.comp (continuous_apply i)

def uniformRanks {n : ℕ} (ν : ProbabilityMeasure (RankCube n)) : Prop :=
  ∀ i, (ν : Measure (RankCube n)).map (rankCoord i) = uniform01

def rankHoldings {n : ℕ} (Q : Family n) (u : RankCube n) : Vec n :=
  fun i => Q i (rankCoord i u)

theorem measurable_rankHoldings {n : ℕ} {Q : Family n} (hQ : ∀ i, Measurable (Q i)) :
    Measurable (rankHoldings Q) :=
  Measurable.of_eval fun i => (hQ i).comp (continuous_rankCoord i).measurable

def holdingsLaw {n : ℕ} (Q : Family n) (ν : ProbabilityMeasure (RankCube n)) :
    Measure (Vec n) :=
  (ν : Measure (RankCube n)).map (rankHoldings Q)

theorem couples_holdingsLaw {n : ℕ} {Q : Family n} (hQ : ∀ i, Measurable (Q i))
    {ν : ProbabilityMeasure (RankCube n)} (hν : uniformRanks ν) :
    couples Q (holdingsLaw Q ν) := by
  refine ⟨by unfold holdingsLaw; infer_instance, ?_⟩
  intro i
  have hProj : Measurable (fun x : Vec n => x i) := (continuous_apply i).measurable
  unfold holdingsLaw
  rw [Measure.map_map hProj (measurable_rankHoldings hQ)]
  change (ν : Measure (RankCube n)).map (Q i ∘ rankCoord i) = _
  rw [← Measure.map_map (hQ i) (continuous_rankCoord i).measurable, hν i]

def rankPayoff {n : ℕ} (Q : Family n) (K : ℝ) (u : RankCube n) : ℝ :=
  max (total (rankHoldings Q u) - K) 0

def rankPrice {n : ℕ} (Q : Family n) (K : ℝ)
    (ν : ProbabilityMeasure (RankCube n)) : ℝ :=
  ∫ u, rankPayoff Q K u ∂(ν : Measure (RankCube n))

theorem continuous_total {n : ℕ} : Continuous (@total n) := by
  unfold total
  fun_prop

theorem call_holdingsLaw {n : ℕ} {Q : Family n} (hQ : ∀ i, Measurable (Q i))
    (ν : ProbabilityMeasure (RankCube n)) (K : ℝ) :
    call (holdingsLaw Q ν) K = rankPrice Q K ν := by
  have hp : Continuous (fun x : Vec n => max (total x - K) 0) :=
    (continuous_total.sub continuous_const).max continuous_const
  exact integral_map (measurable_rankHoldings hQ).aemeasurable
    hp.measurable.aestronglyMeasurable

theorem integrable_rankCoord {n : ℕ} {ν : ProbabilityMeasure (RankCube n)}
    (hν : uniformRanks ν) (i : Fin n) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable f uniform01) :
    Integrable (f ∘ rankCoord i) (ν : Measure (RankCube n)) := by
  apply (integrable_map_measure hf.aestronglyMeasurable
    (continuous_rankCoord i).measurable.aemeasurable).mp
  rwa [hν i]

theorem integrable_rankPayoff {n : ℕ} {ν : ProbabilityMeasure (RankCube n)}
    (hν : uniformRanks ν) {Q : Family n} (hm : ∀ i, Measurable (Q i))
    (hQ : ∀ i, Integrable (Q i) uniform01) (K : ℝ) :
    Integrable (rankPayoff Q K) (ν : Measure (RankCube n)) := by
  have hs : Integrable (fun u => total (rankHoldings Q u)) (ν : Measure (RankCube n)) :=
    integrable_finsetSum _ fun i _ => integrable_rankCoord hν i (hm i) (hQ i)
  exact (hs.sub (integrable_const K)).sup (integrable_const 0)

def l1Distance {n : ℕ} (Q R : Family n) : ℝ :=
  ∑ i, ∫ u, |Q i u - R i u| ∂uniform01

theorem abs_rankPrice_sub_le {n : ℕ} {ν : ProbabilityMeasure (RankCube n)}
    (hν : uniformRanks ν) {Q R : Family n}
    (hmQ : ∀ i, Measurable (Q i)) (hmR : ∀ i, Measurable (R i))
    (hQ : ∀ i, Integrable (Q i) uniform01) (hR : ∀ i, Integrable (R i) uniform01)
    (K : ℝ) : |rankPrice Q K ν - rankPrice R K ν| ≤ l1Distance Q R := by
  have hi (i : Fin n) :
      Integrable (fun u => |Q i (rankCoord i u) - R i (rankCoord i u)|)
        (ν : Measure (RankCube n)) :=
    ((integrable_rankCoord hν i (hmQ i) (hQ i)).sub
      (integrable_rankCoord hν i (hmR i) (hR i))).abs
  rw [rankPrice, rankPrice, ← integral_sub (integrable_rankPayoff hν hmQ hQ K)
    (integrable_rankPayoff hν hmR hR K)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ u, ∑ i, |Q i (rankCoord i u) - R i (rankCoord i u)|
          ∂(ν : Measure (RankCube n)) := by
      apply integral_mono
      · exact ((integrable_rankPayoff hν hmQ hQ K).sub
          (integrable_rankPayoff hν hmR hR K)).abs
      · exact integrable_finsetSum _ (fun i _ => hi i)
      · intro u
        unfold rankPayoff
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        rw [sub_sub_sub_cancel_right]
        unfold total rankHoldings
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = l1Distance Q R := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      apply Finset.sum_congr rfl
      intro i _
      have hg : Measurable (fun x => |Q i x - R i x|) := ((hmQ i).sub (hmR i)).abs
      rw [← integral_map (continuous_rankCoord i).measurable.aemeasurable
        hg.aestronglyMeasurable, hν i]

/-- The set of cube laws with uniform coordinates is closed in the weak topology. -/
theorem isClosed_uniformRanks {n : ℕ} :
    IsClosed {ν : ProbabilityMeasure (RankCube n) | uniformRanks ν} := by
  let uniform : ProbabilityMeasure ℝ := ⟨uniform01, uniform01_probability⟩
  have h (ν : ProbabilityMeasure (RankCube n)) :
      uniformRanks ν ↔ ∀ i, ν.map (rankCoord i) = uniform := by
    constructor
    · intro h i
      exact Subtype.ext (h i)
    · intro h i
      exact congrArg ProbabilityMeasure.toMeasure (h i)
  simp only [Set.ofPred_forall, show {ν : ProbabilityMeasure (RankCube n) | uniformRanks ν} =
    {ν | ∀ i, ν.map (rankCoord i) = uniform} from Set.ext h]
  exact isClosed_iInter fun i =>
    isClosed_eq (ProbabilityMeasure.continuous_map (continuous_rankCoord i)) continuous_const


/-- Weak convergence of rank laws with identical marginals preserves integrable call prices.
The continuous approximation is made in marginal L¹, uniformly in the joint law. -/
theorem tendsto_rankPrice {n : ℕ} {ι : Type*} {l : Filter ι}
    {νs : ι → ProbabilityMeasure (RankCube n)} {ν : ProbabilityMeasure (RankCube n)}
    (hlim : Tendsto νs l (𝓝 ν)) (hνs : ∀ a, uniformRanks (νs a)) (hν : uniformRanks ν)
    {Q : Family n} (hmQ : ∀ i, Measurable (Q i)) (hQ : ∀ i, Integrable (Q i) uniform01)
    (K : ℝ) : Tendsto (fun a => rankPrice Q K (νs a)) l (𝓝 (rankPrice Q K ν)) := by
  let : IsProbabilityMeasure uniform01 := uniform01_probability
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  choose R hR hRi using fun i =>
    (hQ i).exists_boundedContinuous_integral_sub_le hδ
  have hd : l1Distance Q (fun i => R i) ≤ ε / 4 := by
    calc
      _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => by
        simpa only [Real.norm_eq_abs] using hR i
      _ = (n : ℝ) * δ := by simp
      _ ≤ ε / 4 := by
        dsimp [δ]
        have hp : 0 < 4 * ((n : ℝ) + 1) := by positivity
        rw [← mul_div_assoc, div_le_iff₀ hp]
        nlinarith
  let g : C(RankCube n, ℝ) := ⟨rankPayoff (fun i => R i) K, by
    have hc : Continuous (rankHoldings (fun i => R i)) :=
      continuous_pi fun i => (R i).continuous.comp (continuous_rankCoord i)
    exact ((continuous_total.comp hc).sub continuous_const).max continuous_const⟩
  have ht : Tendsto (fun a => rankPrice (fun i => R i) K (νs a)) l
      (𝓝 (rankPrice (fun i => R i) K ν)) :=
    (ProbabilityMeasure.continuous_integral_continuousMap g).continuousAt.tendsto.comp hlim
  filter_upwards [Metric.tendsto_nhds.mp ht (ε / 2) (by positivity)] with a ha
  have h₁ := (abs_rankPrice_sub_le (hνs a) hmQ (fun i => (R i).continuous.measurable)
    hQ hRi K).trans hd
  have h₂ := (abs_rankPrice_sub_le hν hmQ (fun i => (R i).continuous.measurable)
    hQ hRi K).trans hd
  have htri := dist_triangle4 (rankPrice Q K (νs a)) (rankPrice (fun i => R i) K (νs a))
    (rankPrice (fun i => R i) K ν) (rankPrice Q K ν)
  rw [dist_comm (rankPrice (fun i => R i) K ν) (rankPrice Q K ν)] at htri
  simp only [Real.dist_eq] at ha htri ⊢
  linarith

/-- A sequence of uniform rank laws has a weakly convergent subsequence within that class. -/
theorem uniformRanks_subseq {n : ℕ} (νs : ℕ → ProbabilityMeasure (RankCube n))
    (hνs : ∀ m, uniformRanks (νs m)) :
    ∃ ν : ProbabilityMeasure (RankCube n), uniformRanks ν ∧
      ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (νs ∘ f) atTop (𝓝 ν) := by
  exact (isClosed_uniformRanks.isCompact).tendsto_subseq hνs

end Basket
