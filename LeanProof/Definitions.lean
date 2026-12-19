import Mathlib

/-!
# Definitions

The principal theorem statements use the definitions in this file.
Qᵢ is the quantile function of holding i, including its basket weight
unless the weights are written separately. All expected payoffs are
undiscounted unless a discount factor is supplied.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace Basket

/-! ## Probability marginals and basket payoffs -/

/-- A vector of n real holdings, ranks or cut probabilities. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- A family of n real-valued marginal functions. -/
abbrev Family (n : ℕ) := Fin n → ℝ → ℝ

/-- The uniform probability measure on the unit interval. -/
def uniform01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance uniform01_probability : IsProbabilityMeasure uniform01 where
  measure_univ := by simp [uniform01, Real.volume_Ioo]

/-- Standard normal density. -/
def phi (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)

/-- Standard normal cumulative distribution function. -/
def Phi (x : ℝ) : ℝ := ∫ t in Iic x, phi t

/-- Standard normal quantile, used for 0 < u < 1. -/
def Z (u : ℝ) : ℝ := Function.invFun Phi u

variable {n : ℕ}

/-- The sum of the coordinates of a vector. -/
def total (x : Vec n) : ℝ := ∑ i, x i

/-- A nonnegative cut vector with total probability at most one. -/
def feasible (p : Vec n) : Prop := (∀ i, 0 ≤ p i) ∧ total p ≤ 1

/-- Measurable quantile functions, nondecreasing and integrable on (0,1). -/
def rankInput (Q : Family n) : Prop :=
  ∀ i, Measurable (Q i) ∧ MonotoneOn (Q i) (Ioo (0 : ℝ) 1) ∧
    Integrable (Q i) uniform01

/-- Convexity of each marginal quantile composed with the normal CDF. -/
def scoreConvex (Q : Family n) : Prop :=
  ∀ i, ConvexOn ℝ (univ : Set ℝ) (fun z => Q i (Phi z))

/-- A joint probability law whose i-th marginal is Qᵢ of a uniform rank. -/
def couples (Q : Family n) (law : Measure (Vec n)) : Prop :=
  IsProbabilityMeasure law ∧
    ∀ i, Measure.map (fun x : Vec n => x i) law = Measure.map (Q i) uniform01

/-- Undiscounted expected European call payoff on the sum of holdings. -/
def call (law : Measure (Vec n)) (K : ℝ) : ℝ :=
  ∫ x, max (total x - K) 0 ∂law

/-- Undiscounted European put price on the sum of the holdings. -/
def put (law : Measure (Vec n)) (K : ℝ) : ℝ :=
  ∫ x, max (K - total x) 0 ∂law

/-- Sum of the marginal means. -/
def meanSum (Q : Family n) : ℝ := ∑ i, ∫ u, Q i u ∂uniform01

/-- The finite-dimensional cut objective M − KP − ∑ᵢ ∫ Qᵢ over the middle intervals. -/
def cutObjective (Q : Family n) (K : ℝ) (p : Vec n) : ℝ :=
  meanSum Q - K * total p -
    ∑ i, ∫ u in Ioo (total p - p i) (1 - p i), Q i u

/-- Joint probability laws with the marginal quantiles Qᵢ. -/
def jointLaws (Q : Family n) : Set (Measure (Vec n)) :=
  {law | couples Q law}

/-- The undiscounted expected call payoffs over all such joint laws. -/
def callValues (Q : Family n) (K : ℝ) : Set ℝ :=
  (fun law => call law K) '' jointLaws Q

/-- The simplex of nonnegative cut probabilities with total at most one. -/
def cuts (n : ℕ) : Set (Vec n) := {p | feasible p}

/-- All values of the finite-dimensional objective on the cut simplex. -/
def cutValues (Q : Family n) (K : ℝ) : Set ℝ :=
  cutObjective Q K '' cuts n

/-- A joint law with the given usual probability marginals. -/
def couplesMarginals (marginals : Fin n → Measure ℝ) (law : Measure (Vec n)) : Prop :=
  IsProbabilityMeasure law ∧ ∀ i, law.map (fun x => x i) = marginals i

/-- Apply nonnegative portfolio weights to the marginal quantiles. -/
def weightedQuantiles (w : Vec n) (Q : Family n) : Family n :=
  fun i u => w i * Q i u

/-! ## Convex order -/

/-- Convex order between real probability laws, tested by integrable convex functions. -/
def ConvexOrderLE (μ ν : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ univ f → Integrable f μ → Integrable f ν →
    (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν

/-- The probability law of the sum of the holdings. -/
def sumLaw (law : Measure (Vec n)) : Measure ℝ := law.map total

/-- A coupling whose sum is least in convex order among all prescribed couplings. -/
def leastSumLaw (Q : Family n) (law : Measure (Vec n)) : Prop :=
  couples Q law ∧
    ∀ other : Measure (Vec n), couples Q other → ConvexOrderLE (sumLaw law) (sumLaw other)

/-- The call profile of a law agrees with the maximum cut objective at every strike.
Admissibility of the law is supplied separately by `couples` or `leastSumLaw`. -/
def attainedCallProfile (Q : Family n) (law : Measure (Vec n)) : Prop :=
  ∀ K : ℝ, ∃ p : Vec n, feasible p ∧ call law K = cutObjective Q K p ∧
    ∀ q : Vec n, feasible q → cutObjective Q K q ≤ cutObjective Q K p

/-- Existence and uniqueness in law of a least sum with an attained call profile. -/
def ConvexOrderMinimum : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ Q : Family n, rankInput Q → scoreConvex Q →
    ∃ law : Measure (Vec n), leastSumLaw Q law ∧ attainedCallProfile Q law ∧
      ∀ other : Measure (Vec n), leastSumLaw Q other →
        sumLaw other = sumLaw law

/-- The scalar profile of feasible cut objectives. -/
def callProfile (Q : Family n) (K : ℝ) : ℝ :=
  sSup (cutValues Q K)

/-! ## Variational maximisation for arbitrary marginals -/

/-- A function vanishing at zero with all slopes between zero and one. -/
def unitSlope (a : ℝ → ℝ) : Prop :=
  a 0 = 0 ∧ Monotone a ∧ LipschitzWith 1 a

/-- Admissible functions together with a real lower bound on their sum on ∑ xᵢ = K. -/
def functionalFeasible (K : ℝ) (a : Family n) (d : ℝ) : Prop :=
  (∀ i, unitSlope (a i)) ∧ ∀ x : Vec n, total x = K → d ≤ ∑ i, a i (x i)

/-- The variational objective for the undiscounted put payoff. -/
def functionalPutValue (Q a : Family n) (d : ℝ) : ℝ :=
  d - ∑ i, ∫ u, a i (Q i u) ∂uniform01

/-- Variational call objective for arbitrary integrable marginals. -/
def functionalCallValue (Q : Family n) (K : ℝ) (a : Family n) (d : ℝ) : ℝ :=
  meanSum Q - K + functionalPutValue Q a d

/-- All values of the variational call objective over admissible functions
and real constants d. -/
def functionalValues (Q : Family n) (K : ℝ) : Set ℝ :=
  {v | ∃ (a : Family n) (d : ℝ), functionalFeasible K a d ∧
    v = functionalCallValue Q K a d}

/-! ## Lognormal pricing -/

/-- Quantiles of lognormal holdings with log means mu and log standard deviations sd. -/
def logQ (mu sd : Vec n) : Family n :=
  fun i u => Real.exp (mu i + sd i * Z u)

/-- Φ(Φ⁻¹(u) + a), with its continuous extension to the endpoints. -/
def shifted (u a : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1 else Phi (Z u + a)

/-- The cut objective with lognormal quantile integrals evaluated explicitly. -/
def logObjective (mu sd : Vec n) (K : ℝ) (p : Vec n) : ℝ :=
  (∑ i, Real.exp (mu i + sd i ^ 2 / 2) *
    (shifted (p i) (sd i) + shifted (total p - p i) (-sd i))) - K * total p

/-- All joint laws with the prescribed lognormal asset marginals. -/
def lognormalLaws (μ σ : Vec n) : Set (Measure (Vec n)) :=
  {ν | IsProbabilityMeasure ν ∧
    ∀ i, ν.map (fun x => x i) =
      (ProbabilityTheory.gaussianReal (μ i) ⟨(σ i)^2, sq_nonneg _⟩).map Real.exp}

/-- Shifted standard normal CDF: Φ(Φ⁻¹(u) + a), with values 0 and 1 at the endpoints. -/
abbrev Ψ := shifted

/-- Discounted expected payoff of a weighted basket call. -/
def basketCallPrice (discountFactor : ℝ) (w : Vec n)
    (K : ℝ) (ν : Measure (Vec n)) : ℝ :=
  discountFactor * ∫ x, max ((∑ i, w i * x i) - K) 0 ∂ν

/-- Discounted cut objective for the lognormal marginals. -/
def lognormalCutValue (discountFactor : ℝ) (μ σ w : Vec n)
    (K : ℝ) (p : Vec n) : ℝ :=
  discountFactor * ((∑ i, w i * Real.exp (μ i + (σ i)^2 / 2) *
    (Ψ (p i) (σ i) + Ψ ((∑ j, p j) - p i) (-σ i))) - K * ∑ i, p i)

/-! ## Statements used in the proofs -/

/-- One coupling attains the finite-dimensional maximum and minimum call at every strike. -/
def simultaneous (Q : Family n) (obj : ℝ → Vec n → ℝ) : Prop :=
  ∃ law : Measure (Vec n), couples Q law ∧
    ∀ K : ℝ, ∃ p : Vec n, feasible p ∧ call law K = obj K p ∧
      (∀ q : Vec n, feasible q → obj K q ≤ obj K p) ∧
      (∀ other : Measure (Vec n), couples Q other → call law K ≤ call other K)

/-- Universal lower inequality for the cut objective. -/
def LowerBound : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (Q : Family n), rankInput Q →
    ∀ (law : Measure (Vec n)), couples Q law →
      ∀ (K : ℝ) (p : Vec n), feasible p → cutObjective Q K p ≤ call law K

/-- Simultaneous attainment under normal-scale convexity. -/
def TheoremA : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (Q : Family n), rankInput Q → scoreConvex Q →
    simultaneous Q (cutObjective Q)

/-- Simultaneous attainment with explicit lognormal quantile integrals. -/
def CorollaryL : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (mu sd : Vec n), (∀ i, 0 < sd i) →
    rankInput (logQ mu sd) ∧ simultaneous (logQ mu sd) (logObjective mu sd)

/-- Strict convexity of binary Gaussian addition. -/
def GaussianAddition : Prop :=
  StrictConvexOn ℝ {x : ℝ × ℝ | x.1 + x.2 < 0}
    (fun x => Z (Phi x.1 + Phi x.2))

/-- Survival functions corresponding to central normal-score profiles. -/
def survival (z : Family n) : Family n := fun i x => Phi (-(z i x))

/-- The masses at the upper endpoints of the central marginals. -/
def endpoint (z : Family n) : Vec n := fun i => survival z i 1

/-- Shape, endpoint and total mean conditions for the central coupling lemma. -/
def centralInput (z : Family n) : Prop :=
  (∀ i, ContinuousOn (z i) (Icc (0 : ℝ) 1) ∧
    MonotoneOn (z i) (Icc (0 : ℝ) 1) ∧ ConcaveOn ℝ (Icc (0 : ℝ) 1) (z i)) ∧
  total (endpoint z) < 1 ∧
  (∀ i, survival z i 0 + (total (endpoint z) - endpoint z i) ≤ 1) ∧
  (∑ i, ∫ x, survival z i x ∂uniform01) = 1

/-- Existence of a coupling of the conditional central marginals with constant sum one. -/
def centralConclusion (z : Family n) : Prop :=
  ∃ law : Measure (Vec n), IsProbabilityMeasure law ∧
    (∀ᵐ y ∂law, (∀ i, y i ∈ Icc (0 : ℝ) 1) ∧ total y = 1) ∧
    ∀ (i : Fin n) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      (law {y : Vec n | x < y i}).toReal =
        (survival z i x - endpoint z i) / (1 - total (endpoint z))

/-- Central coupling lemma, proved by the perturbation argument. -/
def LemmaC : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (z : Family n), centralInput z → centralConclusion z

end Basket
end
