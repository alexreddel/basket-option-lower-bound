import LeanProof.Algorithm.Accuracy

/-!
# Arithmetic work of the threshold algorithm

In the real-arithmetic oracle model, each scalar arithmetic operation,
comparison, integer floor, and marginal oracle call costs one unit. Vector
storage and structural recursion are bookkeeping in this model. The evaluator
below executes the individual operations and accumulates their costs using
monadic composition. Its value is the exact real mathematical result.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace Basket

/-- The result of an oracle computation and its accumulated arithmetic work. -/
structure Costed (α : Type) where
  value : α
  cost : ℕ

namespace Costed

instance : Monad Costed where
  pure a := ⟨a, 0⟩
  bind x f := let y := f x.value; ⟨y.value, x.cost + y.cost⟩

@[simp] theorem value_pure {α : Type} (a : α) :
    (pure a : Costed α).value = a := rfl
@[simp] theorem cost_pure {α : Type} (a : α) :
    (pure a : Costed α).cost = 0 := rfl
@[simp] theorem value_bind {α β : Type} (x : Costed α) (f : α → Costed β) :
    (x >>= f).value = (f x.value).value := rfl
@[simp] theorem cost_bind {α β : Type} (x : Costed α) (f : α → Costed β) :
    (x >>= f).cost = x.cost + (f x.value).cost := rfl

/-- A single primitive instruction. Used only for scalar operations and the
specified marginal oracles. -/
private def charge {α : Type} (x : α) : Costed α := ⟨x, 1⟩

private def add (x y : ℝ) : Costed ℝ := charge (x+y)
private def sub (x y : ℝ) : Costed ℝ := charge (x-y)
private def mul (x y : ℝ) : Costed ℝ := charge (x*y)
private def div (x y : ℝ) : Costed ℝ := charge (x/y)
private def maximum (x y : ℝ) : Costed ℝ := charge (max x y)
private def minimum (x y : ℝ) : Costed ℝ := charge (min x y)
private def atLeastOne (x : ℝ) : Costed Bool := charge (decide (1 ≤ x))
private def natFloor (x : ℝ) : Costed ℕ := charge ⌊x⌋₊
private def natAdd (x y : ℕ) : Costed ℕ := charge (x+y)
private def natMul (x y : ℕ) : Costed ℕ := charge (x*y)

/-- Evaluate each index once and store its result in a vector. -/
def tabulate {α : Type} : (n : ℕ) → (Fin n → Costed α) → Costed (Vector α n)
  | 0, _ => pure #v[]
  | n+1, f => do
      let values ← tabulate n (fun i => f i.castSucc)
      let value ← f (Fin.last n)
      pure (values.push value)

@[simp] theorem tabulate_value {α : Type} (n : ℕ) (f : Fin n → Costed α) :
    (tabulate n f).value = Vector.ofFn (fun i => (f i).value) := by
  induction n with
  | zero => simp [tabulate]
  | succ n ih => simp [tabulate, ih, Vector.ofFn_succ, Fin.last]

@[simp] theorem tabulate_cost {α : Type} (n : ℕ) (f : Fin n → Costed α) :
    (tabulate n f).cost = ∑ i, (f i).cost := by
  induction n with
  | zero => simp [tabulate]
  | succ n ih => simp [tabulate, ih, Fin.sum_univ_castSucc]

/-- Accumulate a sum, evaluating each operand once and charging each addition. -/
def sum : (n : ℕ) → (Fin n → Costed ℝ) → Costed ℝ
  | 0, _ => pure 0
  | n+1, f => do
      let total ← sum n (fun i => f i.castSucc)
      let term ← f (Fin.last n)
      add total term

@[simp] theorem sum_value (n : ℕ) (f : Fin n → Costed ℝ) :
    (sum n f).value = ∑ i, (f i).value := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp [sum, ih, add, charge, Fin.sum_univ_castSucc]

@[simp] theorem sum_cost (n : ℕ) (f : Fin n → Costed ℝ) :
    (sum n f).cost = (∑ i, (f i).cost) + n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp [sum, ih, add, charge, Fin.sum_univ_castSucc]; omega

end Costed

open Costed

variable {n : ℕ}

-- Each oracle evaluates one quantity of one fixed marginal.
private def cdfOracle (Q : Family n) (i : Fin n) (x : ℝ) : Costed ℝ :=
  charge (ProbabilityTheory.cdf (uniform01.map (Q i)) x)
private def quantileOracle (Q : Family n) (i : Fin n) (u : ℝ) : Costed ℝ :=
  charge (Q i u)
private def integralOracle (Q : Family n) (i : Fin n) (a b : ℝ) : Costed ℝ :=
  charge (∫ u in a..b, Q i u)
private def negativeIntegralOracle (Q : Family n) (i : Fin n) (b : ℝ) : Costed ℝ :=
  charge (∫ u in 0..b, max (-Q i u) 0)

private def meanOracle (Q : Family n) (i : Fin n) : Costed ℝ :=
  charge (∫ u, Q i u ∂uniform01)

/-- The data kept from a successful threshold evaluation. The lower ranks
and the total of the cut vector are reused in the objective calculation. -/
structure ThresholdStepData (n : ℕ) where
  cuts : Vector ℝ n
  lowerRanks : Vector ℝ n
  totalProbability : ℝ
  thresholds : Vector ℝ n

/-- One threshold evaluation. Each shared sum is computed once and its
scalar result is stored before evaluating the other coordinates. -/
def costedThresholdStep (Q : Family n) (K η : ℝ) (H : Vec n) :
    Costed (Option (ThresholdStepData n)) := do
  let p ← tabulate n fun i => do
    let f ← cdfOracle Q i (H i)
    let s ← sub 1 f
    maximum η s
  let P ← Costed.sum n fun i => pure (p.get i)
  let stop ← atLeastOne P
  if stop then pure none else
    let ell ← tabulate n fun i => sub P (p.get i)
    let L ← tabulate n fun i => quantileOracle Q i (ell.get i)
    let Lsum ← Costed.sum n fun i => pure (L.get i)
    let H' ← tabulate n fun i => do
      let others ← sub Lsum (L.get i)
      sub K others
    pure (some ⟨p, ell, P, H'⟩)

private theorem costedThresholdStep_value (Q : Family n) (K η : ℝ) (H : Vec n) :
    (costedThresholdStep Q K η H).value =
      if total (thresholdCuts Q η H) ≥ 1 then none else
        some ⟨Vector.ofFn (thresholdCuts Q η H),
          Vector.ofFn (fun i => total (thresholdCuts Q η H)-thresholdCuts Q η H i),
          total (thresholdCuts Q η H),
          Vector.ofFn (fun i => K - ((∑ j, Q j (total (thresholdCuts Q η H) -
            thresholdCuts Q η H j)) - Q i (total (thresholdCuts Q η H) -
            thresholdCuts Q η H i)))⟩ := by
  simp only [costedThresholdStep, value_bind, tabulate_value, value_pure, cdfOracle,
    sub, maximum, charge, marginalSurvival, thresholdCuts, total, sum_value,
    Vector.get_ofFn, atLeastOne, decide_eq_true_eq]
  split_ifs <;> simp_all [quantileOracle, charge]
  rfl

/-- The arithmetic work of a step is derived from its individual operations,
including the test for early termination. -/
theorem costedThresholdStep_cost (Q : Family n) (K η : ℝ) (H : Vec n) :
    (costedThresholdStep Q K η H).cost ≤ 9*n+1 := by
  simp only [costedThresholdStep, cost_bind, value_bind, tabulate_cost, tabulate_value,
    cost_pure, value_pure, cdfOracle, charge, sub, maximum, sum_cost, sum_value,
    atLeastOne, quantileOracle, Vector.get_ofFn,
    decide_eq_true_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> simp [cost_bind, tabulate_cost, tabulate_value, cost_pure, value_pure,
    Costed.sum_cost, Costed.sum_value, Vector.get_ofFn,
    Finset.sum_const, Fintype.card_fin] <;> omega

/-- Omitting the stored auxiliary data gives the original mathematical step. -/
theorem costedThresholdStep_agrees (Q : Family n) (K η : ℝ) (H : Vec n) :
    (costedThresholdStep Q K η H).value.map
      (fun data => (data.cuts.get, data.thresholds.get)) = thresholdStep Q K η H := by
  rw [costedThresholdStep_value]
  unfold thresholdStep
  simp only [Vector.get_ofFn, total]
  split_ifs <;> simp_all
  funext i
  simp

private def costedObjective (Q : Family n) (K M : ℝ) (data : ThresholdStepData n) :
    Costed ℝ := do
  let middle ← Costed.sum n fun i => do
    let u ← sub 1 (data.cuts.get i)
    let hi ← integralOracle Q i 0 u
    let lo ← integralOracle Q i 0 (data.lowerRanks.get i)
    sub hi lo
  let strikeCost ← mul K data.totalProbability
  let tails ← sub M strikeCost
  sub tails middle

private theorem costedObjective_value (Q : Family n) (K M : ℝ) (data : ThresholdStepData n) :
    (costedObjective Q K M data).value =
      M-K*data.totalProbability-∑ i, (rankPrimitive Q i (1-data.cuts.get i)-
        rankPrimitive Q i (data.lowerRanks.get i)) := by
  simp [costedObjective, integralOracle, rankPrimitive, sub, mul, charge]

private theorem costedObjective_cost (Q : Family n) (K M : ℝ) (data : ThresholdStepData n) :
    (costedObjective Q K M data).cost = 5*n+3 := by
  simp [costedObjective, integralOracle, sub, mul, charge]
  omega

private def costedResidual (H H' : Vec n) : Costed ℝ := do
  let difference ← Costed.sum n fun i => sub (H i) (H' i)
  let denominator ← sub n 1
  let average ← div difference denominator
  maximum 0 average

private theorem costedResidual_value (H H' : Vec n) :
    (costedResidual H H').value = thresholdResidual H H' := by
  simp [costedResidual, thresholdResidual, sub, div, maximum, charge]

private theorem costedResidual_cost (H H' : Vec n) :
    (costedResidual H H').cost = 2*n+3 := by
  simp [costedResidual, sub, div, maximum, charge]
  omega

private def costedUpper (face value : ℝ) (P : ℝ) (H H' : Vec n) : Costed ℝ := do
  let e ← costedResidual H H'
  let remaining ← sub 1 P
  let width ← mul remaining e
  let bound ← add value width
  maximum face bound

@[simp] private theorem costedUpper_value (face value P : ℝ) (H H' : Vec n) :
    (costedUpper face value P H H').value = max face (value+(1-P)*thresholdResidual H H') := by
  simp [costedUpper, costedResidual_value, sub, mul, add, maximum, charge]

@[simp] private theorem costedUpper_cost (face value P : ℝ) (H H' : Vec n) :
    (costedUpper face value P H H').cost = 2*n+7 := by
  simp [costedUpper, costedResidual_cost, sub, mul, add, maximum, charge]

/-- Compute the bracket, stopping before any lower-quantile oracle call
if the cut probabilities reach total one. Means and the face are precomputed. -/
def costedBracketFrom (Q : Family n) (K η M face : ℝ) : ℕ → Vec n → Costed (ℝ × Option ℝ)
  | 0, _ => pure (face, none)
  | k+1, H => do
      let result ← costedThresholdStep Q K η H
      match result with
      | none => pure (face, some face)
      | some data =>
          let value ← costedObjective Q K M data
          let upper ← costedUpper face value data.totalProbability H data.thresholds.get
          let rest ← costedBracketFrom Q K η M face k data.thresholds.get
          let lower ← maximum value rest.1
          let upper' ← minimum upper (rest.2.getD upper)
          pure (lower, some upper')

/-- The bracket loop evaluates the same mathematical algorithm. -/
theorem costedBracketFrom_value (Q : Family n) (K η : ℝ) (k : ℕ) (H : Vec n) :
    (costedBracketFrom Q K η (meanSum Q) (meanSum Q-K) k H).value =
      thresholdBracketFrom Q K η k H := by
  induction k generalizing H with
  | zero => rfl
  | succ k ih =>
    unfold costedBracketFrom thresholdBracketFrom
    rw [value_bind, ← costedThresholdStep_agrees, costedThresholdStep_value]
    split_ifs <;> simp [costedObjective_value, thresholdObjective, total, ih, maximum, minimum, charge, Finset.sum_sub_distrib]

/-- Every successful iteration charges at most 16n+13 units in addition to
its recursive continuation. A terminating iteration charges only its step. -/
theorem costedBracketFrom_cost (Q : Family n) (K η M face : ℝ) (k : ℕ) (H : Vec n) :
    (costedBracketFrom Q K η M face k H).cost ≤ k*(16*n+13) := by
  induction k generalizing H with
  | zero => simp [costedBracketFrom]
  | succ k ih =>
    unfold costedBracketFrom
    simp only [cost_bind]
    cases he : (costedThresholdStep Q K η H).value with
    | none =>
      simp
      have hstep := costedThresholdStep_cost Q K η H
      nlinarith
    | some data =>
      simp only [cost_bind, costedObjective_cost, costedUpper_cost,
        maximum, minimum, charge, cost_pure]
      have hstep := costedThresholdStep_cost Q K η H
      have hrest := ih data.thresholds.get
      nlinarith

/-- Shared data and error budgets calculated once before the iteration. -/
structure ThresholdSetup (n : ℕ) where
  mean : ℝ
  face : ℝ
  thresholds : Vector ℝ n
  tailBudget : ℝ
  floorError : ℝ

def costedSetup (Q : Family n) (K η : ℝ) : Costed (ThresholdSetup n) := do
  let M ← Costed.sum n fun i => meanOracle Q i
  let face ← sub M K
  let nMinusOne ← sub n 1
  let c ← mul nMinusOne η
  let L ← tabulate n fun i => quantileOracle Q i c
  let Lsum ← Costed.sum n fun i => pure (L.get i)
  let H ← tabulate n fun i => do
    let others ← sub Lsum (L.get i)
    sub K others
  let tailWidth ← sub 1 c
  let R ← Costed.sum n fun i => do
    let tail ← integralOracle Q i c 1
    let correction ← mul tailWidth (L.get i)
    sub tail correction
  let s ← mul n η
  let Kpos ← maximum K 0
  let strikeError ← mul Kpos s
  let negativeTail ← Costed.sum n fun i => negativeIntegralOracle Q i s
  let floor ← add strikeError negativeTail
  pure ⟨M, face, H, R, floor⟩

@[simp] theorem costedSetup_value (Q : Family n) (K η : ℝ) :
    (costedSetup Q K η).value =
      ⟨meanSum Q, meanSum Q-K, Vector.ofFn (thresholdStart Q K η),
        initialBudget Q η, floorError Q K η⟩ := by
  simp [costedSetup, meanOracle, integralOracle, negativeIntegralOracle,
    quantileOracle, meanSum, thresholdStart, initialBudget, tailBudget,
    floorError, add, sub, mul, maximum, charge, Finset.sum_sub_distrib]

@[simp] theorem costedSetup_cost (Q : Family n) (K η : ℝ) :
    (costedSetup Q K η).cost = 12*n+8 := by
  simp [costedSetup, meanOracle, integralOracle, negativeIntegralOracle,
    quantileOracle, add, sub, mul, maximum, charge]
  omega

/-- The complete bracket calculation, including initialisation and the
final correction for the probability floor. -/
def costedThresholdBracket (Q : Family n) (K η : ℝ) (k : ℕ) : Costed (ℝ × ℝ) := do
  let setup ← costedSetup Q K η
  let best ← costedBracketFrom Q K η setup.mean setup.face k setup.thresholds.get
  let width ← div setup.tailBudget k
  let upper ← add best.1 width
  let bestUpper ← minimum upper (best.2.getD upper)
  let final ← add bestUpper setup.floorError
  pure (best.1, final)

theorem costedThresholdBracket_value (Q : Family n) (K η : ℝ) (k : ℕ) :
    (costedThresholdBracket Q K η k).value = thresholdBracket Q K η k := by
  have h : (Vector.ofFn (thresholdStart Q K η)).get = thresholdStart Q K η := by
    funext i
    simp
  simp [costedThresholdBracket, costedBracketFrom_value, thresholdBracket,
    h, div, add, minimum, charge]

theorem costedThresholdBracket_cost (Q : Family n) (K η : ℝ) (k : ℕ) :
    (costedThresholdBracket Q K η k).cost ≤ 12*n+12+k*(16*n+13) := by
  simp [costedThresholdBracket, div, add, minimum, charge]
  have h := costedBracketFrom_cost Q K η (meanSum Q) (meanSum Q-K) k
    (Vector.ofFn (thresholdStart Q K η)).get
  omega

private def costedPrecisionFloor (n : ℕ) (K ε : ℝ) : Costed ℝ := do
  let pos ← maximum K 0
  let denom ← add pos 1
  let ratio ← div ε denom
  let s ← minimum 1 ratio
  let dn ← mul 2 n
  div s dn

private def costedIterationCount (n : ℕ) (A ε : ℝ) : Costed ℕ := do
  let a ← mul 2 A
  let v ← div a ε
  let m ← natFloor v
  let m' ← natAdd m 1
  natMul m' n

/-- Full fixed-accuracy evaluator. Both the floor and the iteration limit
are calculated by charged scalar instructions. -/
def costedThresholdSolve (Q : Family n) (K A ε : ℝ) : Costed (ℝ × ℝ) := do
  let η ← costedPrecisionFloor n K ε
  let k ← costedIterationCount n A ε
  costedThresholdBracket Q K η k

theorem costedThresholdSolve_value (Q : Family n) (K A ε : ℝ) :
    (costedThresholdSolve Q K A ε).value =
      thresholdBracket Q K (precisionFloor n K ε) ((⌊2*A/ε⌋₊+1)*n) := by
  simp [costedThresholdSolve, costedPrecisionFloor, costedIterationCount,
    precisionFloor, costedThresholdBracket_value, maximum, minimum, add, div,
    mul, natFloor, natAdd, natMul, charge]

theorem costedThresholdSolve_cost (Q : Family n) (K A ε : ℝ) :
    (costedThresholdSolve Q K A ε).cost ≤ 12*n+23+((⌊2*A/ε⌋₊+1)*n)*(16*n+13) := by
  simp [costedThresholdSolve, costedPrecisionFloor, costedIterationCount,
    maximum, minimum, add, div, mul, natFloor, natAdd, natMul, charge]
  have h := costedThresholdBracket_cost Q K (precisionFloor n K ε) ((⌊2*A/ε⌋₊+1)*n)
  unfold precisionFloor at h
  omega

/-- The former analytic work estimate bounds the accumulated cost. -/
theorem costedThresholdSolve_work (Q : Family n) (K A ε : ℝ) (hn : 2 ≤ n) :
    (costedThresholdSolve Q K A ε).cost ≤ thresholdWork n ((⌊2*A/ε⌋₊+1)*n) := by
  apply (costedThresholdSolve_cost Q K A ε).trans
  unfold thresholdWork thresholdEvaluationWork thresholdStepWork
  exact add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

/-- The actual accumulated arithmetic cost has a quadratic bound, including
initialisation, termination and the error correction for the unrestricted optimum. -/
theorem costed_threshold_fixed_accuracy (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ (n : ℕ) (_hn : 2 ≤ n) (Q : Family n),
      rankInput Q → scoreConvex Q →
      (∀ i u, u ∈ Ioo (0 : ℝ) 1 → 0 ≤ Q i u) →
      (∀ i, (∫ u, Q i u ∂uniform01) ≤ A) → ∀ K : ℝ,
        let m := ⌊2*A/ε⌋₊+1
        let run := costedThresholdSolve Q K A ε
        run.value = thresholdBracket Q K (precisionFloor n K ε) (m*n) ∧
        run.value.1 ≤ sInf (callValues Q K) ∧
        sInf (callValues Q K) ≤ run.value.2 ∧
        run.value.2-run.value.1 ≤ ε ∧
        run.cost ≤ 64*(m+1)*n*n ∧
        (run.cost : ℝ) ≤ 128*(1+A/ε)*(n : ℝ)^2 := by
  intro n hn Q hQ hG hNonneg hmean K
  dsimp only
  rw [costedThresholdSolve_value]
  obtain ⟨hl, hu, hw, hc⟩ := threshold_fixed_accuracy A ε hA hε n hn Q hQ hG hNonneg hmean K
  have hcost := (costedThresholdSolve_work Q K A ε hn).trans hc
  refine ⟨rfl, hl, hu, hw, hcost, ?_⟩
  have hfloor := Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hA) hε.le)
  have hbound : 64*((⌊2*A/ε⌋₊ : ℕ) + 2 : ℝ) ≤ 128*(1+A/ε) := by
    linarith [show 2*A/ε = 2*(A/ε) by ring]
  calc
    _ ≤ (64 : ℝ)*((⌊2*A/ε⌋₊ : ℕ)+2)*(n : ℝ)*(n : ℝ) := by
      exact_mod_cast (show (costedThresholdSolve Q K A ε).cost ≤ 64*(⌊2*A/ε⌋₊+2)*n*n by
        simpa [Nat.add_assoc] using hcost)
    _ = (64*((⌊2*A/ε⌋₊ : ℕ)+2))*(n : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)

end Basket
