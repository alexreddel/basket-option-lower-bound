import LeanProof.Algorithm.Convergence

/-! The threshold algorithm gives an explicit certified bracket for the
unrestricted maximum and an analytic work estimate at fixed absolute accuracy.
The costed implementation and its accumulated work proofs are in `Costed.lean`. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace Basket

variable {n : ℕ}

/-- The final bracket intersects the upper bounds obtained in the iteration
with the proved tail-budget bound, and adds the loss from imposing the floor. -/
def thresholdBracket (Q : Family n) (K η : ℝ) (k : ℕ) : ℝ × ℝ :=
  let best := thresholdBracketFrom Q K η k (thresholdStart Q K η)
  let upper := best.1+initialBudget Q η/(k : ℝ)
  (best.1, min upper (best.2.getD upper)+floorError Q K η)

/-- A valid bracket for the finite-dimensional maximum, with width at most
R((n-1)η)/k plus the probability-floor error. -/
theorem threshold_bracket_correct {Q : Family n} (hQ : rankInput Q) (hG : scoreConvex Q)
    (hn : 2 ≤ n) (K : ℝ) {η : ℝ} (hη : 0 < η) (hs : (n : ℝ)*η < 1)
    {k : ℕ} (hk : 0 < k) :
    (thresholdBracket Q K η k).1 ≤ callProfile Q K ∧
      callProfile Q K ≤ (thresholdBracket Q K η k).2 ∧
      (thresholdBracket Q K η k).2-(thresholdBracket Q K η k).1 ≤
        initialBudget Q η/(k : ℝ)+floorError Q K η := by
  obtain ⟨p, hp, hmax⟩ := objective_attains_max hQ K
  have hg : IsGreatest (cutValues Q K) (cutObjective Q K p) :=
    ⟨⟨p, hp, rfl⟩, by rintro _ ⟨r, hr, rfl⟩; exact hmax r hr⟩
  have hprof : callProfile Q K = cutObjective Q K p := hg.csSup_eq
  obtain ⟨q, hq, hqmax⟩ := floorMaximum_attained hQ K hη.le hs.le
  have hfloor : floorMaximum Q K η ≤ callProfile Q K := by
    rw [floorMaximum, hqmax.csSup_eq, hprof]
    exact hmax _ (floorCuts_feasible hη.le hq)
  have hconv := threshold_converges hQ hG hn K hη hs hk
  have hu := threshold_upper_valid hQ hG hn K hη hs k hconv.2
  have herror := floor_error_bound hQ (by omega) K hη.le hs.le hp
  rw [← hprof] at herror
  refine ⟨hconv.1.trans hfloor, ?_, ?_⟩
  · change callProfile Q K ≤ min (thresholdValue Q K η k+initialBudget Q η/(k : ℝ))
      ((thresholdBracketFrom Q K η k (thresholdStart Q K η)).2.getD
        (thresholdValue Q K η k+initialBudget Q η/(k : ℝ)))+floorError Q K η
    exact herror.trans (add_le_add_left (le_min hconv.2 hu) _)
  · change min (thresholdValue Q K η k+initialBudget Q η/(k : ℝ))
      ((thresholdBracketFrom Q K η k (thresholdStart Q K η)).2.getD
        (thresholdValue Q K η k+initialBudget Q η/(k : ℝ)))+floorError Q K η-
      thresholdValue Q K η k ≤ _
    linarith [min_le_left (thresholdValue Q K η k+initialBudget Q η/(k : ℝ))
      ((thresholdBracketFrom Q K η k (thresholdStart Q K η)).2.getD
        (thresholdValue Q K η k+initialBudget Q η/(k : ℝ)))]

/-- The same bracket encloses the minimum expected basket call payoff. -/
theorem threshold_basket_price {Q : Family n} (hQ : rankInput Q) (hG : scoreConvex Q)
    (hn : 2 ≤ n) (K : ℝ) {η : ℝ} (hη : 0 < η) (hs : (n : ℝ)*η < 1)
    {k : ℕ} (hk : 0 < k) :
    (thresholdBracket Q K η k).1 ≤ sInf (callValues Q K) ∧
      sInf (callValues Q K) ≤ (thresholdBracket Q K η k).2 ∧
      (thresholdBracket Q K η k).2-(thresholdBracket Q K η k).1 ≤
        initialBudget Q η/(k : ℝ)+floorError Q K η := by
  obtain ⟨law, hlaw, hw⟩ := theoremA n (by omega) Q hQ hG
  obtain ⟨p, hp, he, hmax, hmin⟩ := hw K
  have hleast : IsLeast (callValues Q K) (call law K) :=
    ⟨⟨law, hlaw, rfl⟩, by rintro _ ⟨other, ho, rfl⟩; exact hmin other ho⟩
  have hg : IsGreatest (cutValues Q K) (cutObjective Q K p) :=
    ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax q hq⟩
  rw [hleast.csInf_eq, he, ← hg.csSup_eq]
  exact threshold_bracket_correct hQ hG hn K hη hs hk

/-- For nonnegative holdings with means bounded by A, the total tail budget
is bounded by nA. -/
theorem initialBudget_le {Q : Family n} (hQ : rankInput Q) (hn : 2 ≤ n)
    (hNonneg : ∀ i u, u ∈ Ioo (0 : ℝ) 1 → 0 ≤ Q i u)
    {A : ℝ} (hmean : ∀ i, (∫ u, Q i u ∂uniform01) ≤ A)
    {η : ℝ} (hη : 0 < η) (hs : (n : ℝ)*η < 1) : initialBudget Q η ≤ (n : ℝ)*A := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  let c := ((n : ℝ)-1)*η
  have hc : c ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos (sub_pos.mpr hn') hη, by dsimp [c]; linarith⟩
  unfold initialBudget
  calc
    _ ≤ ∑ _i : Fin n, A := Finset.sum_le_sum fun i _ => by
      change tailBudget Q i c ≤ A
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (rank_interval_integrable (hQ i).2.2 le_rfl hc.1.le hc.2.le)
        (rank_interval_integrable (hQ i).2.2 hc.1.le hc.2.le le_rfl)
      have hlow : 0 ≤ ∫ u in 0..c, Q i u := by
        rw [rank_interval_as_integral _ hc.1.le]
        exact setIntegral_nonneg measurableSet_Ioo fun u hu => hNonneg i u ⟨hu.1, hu.2.trans hc.2⟩
      rw [rank_interval_as_integral _ zero_le_one] at hsplit
      have hm := hmean i
      change (∫ u in Ioo (0 : ℝ) 1, Q i u) ≤ A at hm
      unfold tailBudget
      linarith [mul_nonneg (sub_nonneg.mpr hc.2.le) (hNonneg i c hc)]
    _ = _ := by simp

/-- The probability floor depends on the strike and requested accuracy. -/
def precisionFloor (n : ℕ) (K ε : ℝ) : ℝ :=
  min 1 (ε/(max K 0+1))/(2*(n : ℝ))

private theorem precisionFloor_bounds (hn : 0 < n) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < precisionFloor n K ε ∧ (n : ℝ)*precisionFloor n K ε < 1 ∧
      max K 0*((n : ℝ)*precisionFloor n K ε) ≤ ε/2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let c := max K 0
  have hc : 0 ≤ c := le_max_right _ _
  let s := min 1 (ε/(c+1))
  have hs : 0 < s := lt_min zero_lt_one (div_pos hε (by linarith))
  have hs₁ : s ≤ 1 := min_le_left _ _
  have hs₂ : s ≤ ε/(c+1) := min_le_right _ _
  have hprod : (n : ℝ)*precisionFloor n K ε = s/2 := by
    change (n : ℝ)*(s/(2*(n : ℝ))) = s/2
    field_simp
  refine ⟨div_pos hs (by positivity), by rw [hprod]; linarith, ?_⟩
  rw [hprod]
  change c*(s/2) ≤ ε/2
  have h := (le_div_iff₀ (show 0 < c+1 by linarith)).1 hs₂
  nlinarith

/-! Conservative arithmetic work allowances for the entire computation.
They include initialisation, objective and residual evaluation, bracket
maintenance and final correction. The proof that these bound the cost
accumulated by individual operations is in `Costed.lean`. -/

def thresholdEvaluationWork (n : ℕ) : ℕ :=
  thresholdStepWork n + (12*n+4) + (4*n+8)

def thresholdWork (n k : ℕ) : ℕ := 16*n+16+k*thresholdEvaluationWork n

theorem thresholdWork_linear (n k : ℕ) : thresholdWork n k ≤ (k+1)*(40*n+24) := by
  unfold thresholdWork thresholdEvaluationWork thresholdStepWork
  nlinarith

/-- Fixed absolute accuracy with uniformly bounded nonnegative marginal means.
The number of evaluations is a fixed multiple of the number of holdings,
and the total arithmetic work is bounded by a fixed multiple of n². -/
theorem threshold_fixed_accuracy (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ (n : ℕ) (hn : 2 ≤ n) (Q : Family n),
      rankInput Q → scoreConvex Q →
      (∀ i u, u ∈ Ioo (0 : ℝ) 1 → 0 ≤ Q i u) →
      (∀ i, (∫ u, Q i u ∂uniform01) ≤ A) → ∀ K : ℝ,
        let m := ⌊2*A/ε⌋₊+1
        let η := precisionFloor n K ε
        let k := m*n
        let bracket := thresholdBracket Q K η k
        bracket.1 ≤ sInf (callValues Q K) ∧ sInf (callValues Q K) ≤ bracket.2 ∧
        bracket.2-bracket.1 ≤ ε ∧ thresholdWork n k ≤ 64*(m+1)*n*n := by
  intro n hn Q hQ hG hNonneg hmean K
  let m := ⌊2*A/ε⌋₊+1
  have hm : 2*A/ε < (m : ℝ) := by
    simpa [m] using Nat.lt_floor_add_one (2*A/ε)
  have hm' : (0 : ℝ) < m := (div_nonneg (by positivity) hε.le).trans_lt hm
  have hm₀ : 0 < m := by exact_mod_cast hm'
  let η := precisionFloor n K ε
  let k := m*n
  have hη := precisionFloor_bounds (by omega : 0 < n) K hε
  have hk : 0 < k := Nat.mul_pos hm₀ (by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hprice := threshold_basket_price hQ hG hn K hη.1 hη.2.1 hk
  have hb := initialBudget_le hQ hn hNonneg hmean hη.1 hη.2.1
  have hfloor := floorError_nonnegative_holdings K hNonneg hη.1.le hη.2.1.le
  have hR : initialBudget Q η/(k : ℝ) ≤ ε/2 := by
    apply (div_le_iff₀ hk').2
    have hh := (div_lt_iff₀ hε).1 hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have he : (k : ℝ) = (m : ℝ)*n := by simp [k]
    rw [he]
    exact hb.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hh.le) hn'.le])
  refine ⟨hprice.1, hprice.2.1, ?_, ?_⟩
  · rw [hfloor] at hprice
    linarith [hprice.2.2, hη.2.2]
  · calc
      _ ≤ (k+1)*(40*n+24) := thresholdWork_linear n k
      _ ≤ ((m+1)*n)*(64*n) := Nat.mul_le_mul (by dsimp [k]; nlinarith) (by omega)
      _ = _ := by ring

end Basket
