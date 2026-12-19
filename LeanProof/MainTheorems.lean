import LeanProof.Proofs.Finance.LognormalPricing
import LeanProof.Proofs.Duality.Sharp
import LeanProof.Algorithm.Costed
import LeanProof.Algorithm.Grid

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace Basket

/-!
# Main theorems

Qᵢ denotes the integrable quantile of holding i, including its basket weight.
rankInput Q requires measurable, nondecreasing integrable quantiles on (0,1).
Φ is the standard normal CDF. The set cuts n consists of pᵢ ≥ 0 with ∑ᵢ pᵢ ≤ 1.
The optimisation definitions are in LeanProof.Definitions.
-/

/-- Least sum in convex order.
If every Qᵢ ∘ Φ is convex, one joint law minimises the expected value of
every integrable convex function of the sum. The sum law is unique. -/
theorem least_sum_in_convex_order
    {n : ℕ} (hn : 0 < n) (Q : Family n) (hQ : rankInput Q)
    (hConvex : ∀ i, ConvexOn ℝ univ (fun z => Q i (Phi z))) :
    ∃ law ∈ jointLaws Q,
      (∀ other ∈ jointLaws Q, ∀ f : ℝ → ℝ, ConvexOn ℝ univ f →
        Integrable f (sumLaw law) → Integrable f (sumLaw other) →
        (∫ s, f s ∂sumLaw law) ≤ ∫ s, f s ∂sumLaw other) ∧
      (∀ K : ℝ, ∃ p ∈ cuts n, call law K = cutObjective Q K p ∧
        ∀ q ∈ cuts n, cutObjective Q K q ≤ cutObjective Q K p) ∧
      (∀ other, leastSumLaw Q other → sumLaw other = sumLaw law) ∧
      (∀ K : ℝ, ProbabilityTheory.cdf (sumLaw law) K =
        1 + derivWithin (callProfile Q) (Ioi K) K) := by
  obtain ⟨law, ⟨hl, hleast⟩, hp, hu⟩ := convexOrderMinimum n hn Q hQ hConvex
  exact ⟨law, hl, hleast, hp, hu, cdf_sumLaw_eq_profile_deriv hQ hl hp⟩

/-- Finite-dimensional maximum.
For lognormal marginals, or more generally when every Qᵢ ∘ Φ is convex,
the minimum expected basket call payoff equals the maximum of the
quantile-integral formula. Both extrema are attained at every strike. -/
theorem sharp_basket_call_price
    {n : ℕ} (hn : 0 < n) (Q : Family n) (hQ : rankInput Q)
    (hConvex : ∀ i, ConvexOn ℝ univ (fun z => Q i (Phi z))) :
    ∃ law ∈ jointLaws Q, ∀ K : ℝ, ∃ p ∈ cuts n,
      sInf ((fun ν : Measure (Vec n) =>
        ∫ x, max ((∑ i, x i) - K) 0 ∂ν) '' jointLaws Q) =
      sSup ((fun q : Vec n =>
        (∑ i, ∫ u, Q i u ∂uniform01) - K * (∑ i, q i) -
          ∑ i, ∫ u in Ioo ((∑ j, q j) - q i) (1 - q i), Q i u) '' cuts n) ∧
      call law K = sInf (callValues Q K) ∧
      cutObjective Q K p = sSup (cutValues Q K) :=
  call_extrema_of_theoremA theoremA hn Q hQ hConvex

/-- Algorithm at fixed numerical accuracy.
Suppose every Qᵢ ∘ Φ is convex, the holdings are nonnegative and their means
are bounded by A. At most m × n threshold evaluations enclose the sharp
lower payoff within ε > 0, where m = floor(2A/ε) + 1.
The costed evaluator has the same output as the threshold algorithm.
Its accumulated unit-cost arithmetic work is O(n²(1 + A/ε)). -/
theorem convex_basket_algorithms
    (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ (n : ℕ) (_hn : 2 ≤ n) (Q : Family n),
      rankInput Q → (∀ i, ConvexOn ℝ univ (fun z => Q i (Phi z))) →
      (∀ i u, u ∈ Ioo (0 : ℝ) 1 → 0 ≤ Q i u) →
      (∀ i, (∫ u, Q i u ∂uniform01) ≤ A) → ∀ K : ℝ,
        let m := ⌊2*A/ε⌋₊+1
        let run := costedThresholdSolve Q K A ε
        run.value = thresholdBracket Q K (precisionFloor n K ε) (m*n) ∧
        run.value.1 ≤ sInf (callValues Q K) ∧ sInf (callValues Q K) ≤ run.value.2 ∧
        run.value.2 - run.value.1 ≤ ε ∧
        run.cost ≤ 64*(m+1)*n*n ∧
        (run.cost : ℝ) ≤ 128*(1+A/ε)*(n : ℝ)^2 :=
  costed_threshold_fixed_accuracy A ε hA hε

/-- Variational maximum for arbitrary integrable marginals.
The minimum expected basket call payoff equals a maximum over
nondecreasing 1-Lipschitz functions aᵢ vanishing at zero and a constant d
satisfying d ≤ ∑ᵢ aᵢ(xᵢ) whenever ∑ᵢ xᵢ = K. Both extrema are attained. -/
theorem arbitrary_marginals_exact_maximum
    {n : ℕ} (hn : 0 < n) (Q : Family n) (hQ : rankInput Q) (K : ℝ) :
    ∃ law ∈ jointLaws Q, ∃ (a : Family n) (d : ℝ), functionalFeasible K a d ∧
      sInf (callValues Q K) =
        sSup {v : ℝ | ∃ (b : Family n) (c : ℝ), functionalFeasible K b c ∧
          v = (∑ i, ∫ u, Q i u ∂uniform01) - K +
            (c - ∑ i, ∫ u, b i (Q i u) ∂uniform01)} ∧
      IsLeast (callValues Q K) (call law K) ∧
      IsGreatest (functionalValues Q K) (functionalCallValue Q K a d) :=
  functional_extrema hn hQ K

/-- Corollary. Sharp European basket call price for lognormal marginals.
The log stock prices have normal marginals N(μᵢ, σᵢ²), wᵢ are the
nonnegative basket weights and discountFactor is the present value of
one unit of currency at expiry. Ψ(u,a) = Φ(Φ⁻¹(u) + a), extended to 0 and 1.
One joint law attains the minimum discounted payoff at every strike. -/
theorem sharp_lognormal_basket_call_price
    {n : ℕ} (hn : 1 ≤ n) (discountFactor : ℝ) (hDiscount : 0 < discountFactor)
    (μ σ w : Vec n) (hσ : ∀ i, 0 < σ i) (hw : ∀ i, 0 ≤ w i) :
    ∃ law ∈ lognormalLaws μ σ, ∀ K : ℝ, ∃ p ∈ cuts n,
      sInf ((fun ν : Measure (Vec n) =>
        discountFactor * ∫ x, max ((∑ i, w i * x i) - K) 0 ∂ν) '' lognormalLaws μ σ) =
      sSup ((fun q : Vec n =>
        discountFactor * ((∑ i, w i * Real.exp (μ i + (σ i)^2 / 2) *
          (Ψ (q i) (σ i) + Ψ ((∑ j, q j) - q i) (-σ i))) -
          K * ∑ i, q i)) '' cuts n) ∧
      basketCallPrice discountFactor w K law =
        sInf (basketCallPrice discountFactor w K '' lognormalLaws μ σ) ∧
      lognormalCutValue discountFactor μ σ w K p =
        sSup (lognormalCutValue discountFactor μ σ w K '' cuts n) :=
  lognormal_pricing_of_theoremA theoremA hn discountFactor hDiscount μ σ w hσ hw

end Basket
