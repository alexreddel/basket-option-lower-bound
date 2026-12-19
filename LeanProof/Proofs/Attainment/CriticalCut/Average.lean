import LeanProof.Proofs.Attainment.Cuts
import LeanProof.Proofs.Ranks.UniformRanks

/-! The integrated middle ranks and their derivative. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

set_option maxHeartbeats 800000

namespace Basket

variable {n : ℕ}

def middleMass (Q : Family n) (p : Vec n) : ℝ :=
  ∑ i, ∫ u in Ioo (lowerRank p i) (1 - p i), Q i u

def middleAverage (Q : Family n) (p : Vec n) : ℝ :=
  middleMass Q p / (1 - total p)

def rankPrimitive (Q : Family n) (i : Fin n) (v : ℝ) : ℝ :=
  ∫ u in 0..v, Q i u

theorem middleMass_eq_primitive {Q : Family n} (hQ : rankInput Q)
    {p : Vec n} (hp : feasible p) :
    middleMass Q p = ∑ i, (rankPrimitive Q i (1 - p i) - rankPrimitive Q i (lowerRank p i)) := by
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨ha, hab, hb⟩ := feasible_cut_bounds hp i
  rw [← lowerRank_eq_total_sub] at ha hab
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable (Q i) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 <|
      (hQ i).2.2.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hi le_rfl ha (hab.trans hb)) (hi ha hab hb)
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at he
  unfold rankPrimitive
  linarith

theorem hasDerivAt_rankPrimitive {Q : Family n} (hQ : rankInput Q)
    (hC : ∀ i, ContinuousOn (Q i) (Ioo (0 : ℝ) 1)) (i : Fin n)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (rankPrimitive Q i) (Q i v) v :=
  (intervalIntegral.integral_hasStrictDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv.1.le).2 <|
      (hQ i).2.2.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hv.2.le) le_rfl))
    (hQ i).1.stronglyMeasurable.stronglyMeasurableAtFilter
    ((hC i v hv).continuousAt (isOpen_Ioo.mem_nhds hv))).hasDerivAt

def interiorCuts {n : ℕ} (p : Vec n) : Prop :=
  (∀ i, 0 < p i) ∧ total p < 1

theorem interiorCuts_feasible {p : Vec n} (hp : interiorCuts p) : feasible p :=
  ⟨fun i => (hp.1 i).le, hp.2.le⟩

theorem isOpen_interiorCuts (n : ℕ) : IsOpen {p : Vec n | interiorCuts p} := by
  have heq : {p : Vec n | interiorCuts p} =
      (⋂ i : Fin n, {p : Vec n | 0 < p i}) ∩ {p : Vec n | total p < 1} := by
    ext p
    simp [interiorCuts]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i : Fin n => isOpen_lt continuous_const
    (continuous_apply i)).inter (isOpen_lt (by unfold total; fun_prop) continuous_const)

theorem interiorCuts_rank_bounds {p : Vec n} (hn : 2 ≤ n) (hp : interiorCuts p)
    (i : Fin n) : lowerRank p i ∈ Ioo (0 : ℝ) 1 ∧ 1 - p i ∈ Ioo (0 : ℝ) 1 := by
  have hp' := interiorCuts_feasible hp
  have hn₀ := lowerRank_pos hn hp.1 i
  have hab := lowerRank_lt_upperRank (i := i) hp.2
  have hupper : 1 - p i < 1 := by linarith [hp.1 i]
  exact ⟨⟨hn₀, hab.trans hupper⟩, ⟨hn₀.trans hab, hupper⟩⟩

def varyCut (p : Vec n) (i : Fin n) (t : ℝ) : Vec n :=
  fun j => p j + if j = i then t else 0

@[simp] theorem varyCut_zero (p : Vec n) (i : Fin n) :
    varyCut p i 0 = p := by ext j; simp [varyCut]

theorem total_varyCut (p : Vec n) (i : Fin n) (t : ℝ) :
    total (varyCut p i t) = total p + t := by
  simp [total, varyCut, Finset.sum_add_distrib]

theorem lowerRank_varyCut (p : Vec n) (i j : Fin n) (t : ℝ) :
    lowerRank (varyCut p i t) j = lowerRank p j + if j = i then 0 else t := by
  simp only [lowerRank_eq_total_sub, total_varyCut, varyCut]
  split_ifs <;> ring

private theorem continuous_varyCut (p : Vec n) (i : Fin n) :
    Continuous (varyCut p i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i <;> simp only [varyCut, h, ite_true, ite_false] <;> fun_prop

/-- At an interior minimizer of the middle average, all branch
levels agree with that average. -/
theorem tailLevel_eq_middleAverage_of_min {Q : Family n} (hQ : rankInput Q)
    (hC : ∀ i, ContinuousOn (Q i) (Ioo (0 : ℝ) 1)) (hn : 2 ≤ n)
    {p : Vec n} (hp : interiorCuts p)
    (hmin : ∀ q, feasible q → total q < 1 → middleAverage Q p ≤ middleAverage Q q)
    (i : Fin n) : tailLevel Q p i = middleAverage Q p := by
  let f (t : ℝ) := middleMass Q (varyCut p i t) -
    middleAverage Q p * (1 - total (varyCut p i t))
  let g (t : ℝ) := (∑ j, (rankPrimitive Q j (1 - varyCut p i t j) -
    rankPrimitive Q j (lowerRank (varyCut p i t) j))) -
    middleAverage Q p * (1 - (total p + t))
  have hnhood : ∀ᶠ t : ℝ in 𝓝 0, interiorCuts (varyCut p i t) := by
    have hmem : {q : Vec n | interiorCuts q} ∈ 𝓝 (varyCut p i 0) :=
      (isOpen_interiorCuts n).mem_nhds (by simpa using hp)
    exact (continuous_varyCut p i).continuousAt.eventually_mem hmem
  have hfg : f =ᶠ[𝓝 0] g := by
    filter_upwards [hnhood] with t ht
    dsimp only [f, g]
    rw [middleMass_eq_primitive hQ (interiorCuts_feasible ht), total_varyCut]
  have hf0 : f 0 = 0 := by
    simp only [f, varyCut_zero, middleAverage]
    rw [div_mul_cancel₀ _ (by linarith [hp.2] : 1 - total p ≠ 0)]
    ring
  have hfmin : IsLocalMin f 0 := by
    filter_upwards [hnhood] with t ht
    rw [hf0]
    have h := hmin _ (interiorCuts_feasible ht) ht.2
    exact sub_nonneg.mpr ((le_div_iff₀ (sub_pos.mpr ht.2)).1 h)
  have hu (j : Fin n) : HasDerivAt (fun t => 1 - varyCut p i t j)
      (if j = i then -1 else 0) 0 := by
    by_cases hj : j = i
    · have h := ((hasDerivAt_id (0 : ℝ)).neg.const_add (1 - p j))
      simp only [hj, ite_true]
      convert h using 1
      funext t
      simp only [varyCut, hj, ite_true, Pi.neg_apply, id_eq]
      ring
    · simpa [varyCut, hj] using hasDerivAt_const (0 : ℝ) (1 - p j)
  have hl (j : Fin n) : HasDerivAt (fun t => lowerRank (varyCut p i t) j)
      (if j = i then 0 else 1) 0 := by
    by_cases hj : j = i
    · simpa [lowerRank_varyCut, hj] using hasDerivAt_const (0 : ℝ) (lowerRank p j)
    · simpa [lowerRank_varyCut, hj] using (hasDerivAt_id (0 : ℝ)).const_add (lowerRank p j)
  have hterm (j : Fin n) :
      HasDerivAt (fun t => rankPrimitive Q j (1 - varyCut p i t j) -
        rankPrimitive Q j (lowerRank (varyCut p i t) j))
        (if j = i then -upperCut Q p i else -lowerCut Q p j) 0 := by
    obtain ⟨hj₁, hj₂⟩ := interiorCuts_rank_bounds hn hp j
    have hu' : HasDerivAt (rankPrimitive Q j) (Q j (1 - p j))
        (1 - varyCut p i 0 j) := by simpa using hasDerivAt_rankPrimitive hQ hC j hj₂
    have hl' : HasDerivAt (rankPrimitive Q j) (Q j (lowerRank p j))
        (lowerRank (varyCut p i 0) j) := by simpa using hasDerivAt_rankPrimitive hQ hC j hj₁
    have huc : HasDerivAt (fun t => rankPrimitive Q j (1 - varyCut p i t j))
        (Q j (1 - p j) * (if j = i then -1 else 0)) 0 :=
      HasDerivAt.comp (h₂ := rankPrimitive Q j) (h := fun t : ℝ => 1 - varyCut p i t j)
        (0 : ℝ) hu' (hu j)
    have hlc : HasDerivAt (fun t => rankPrimitive Q j (lowerRank (varyCut p i t) j))
        (Q j (lowerRank p j) * (if j = i then 0 else 1)) 0 :=
      HasDerivAt.comp (h₂ := rankPrimitive Q j) (h := fun t : ℝ => lowerRank (varyCut p i t) j)
        (0 : ℝ) hl' (hl j)
    have h := huc.sub hlc
    change HasDerivAt (fun t => rankPrimitive Q j (1 - varyCut p i t j) -
      rankPrimitive Q j (lowerRank (varyCut p i t) j))
      (Q j (1 - p j) * (if j = i then -1 else 0) -
        Q j (lowerRank p j) * (if j = i then 0 else 1)) 0 at h
    by_cases hj : j = i
    · subst j
      simpa only [ite_true, mul_neg, mul_one, mul_zero, sub_zero, upperCut] using h
    · simpa only [hj, ite_false, mul_zero, mul_one, zero_sub, lowerCut] using h
  have hsum : (∑ j : Fin n, if j = i then -upperCut Q p i else -lowerCut Q p j) =
      -tailLevel Q p i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ite_true]
    have hrest : (∑ j ∈ Finset.univ.erase i, if j = i then -upperCut Q p i else -lowerCut Q p j) =
        ∑ j ∈ Finset.univ.erase i, -lowerCut Q p j :=
      Finset.sum_congr rfl (fun j hj => by simp only [Finset.ne_of_mem_erase hj, ite_false])
    rw [hrest, Finset.sum_neg_distrib]
    unfold tailLevel
    ring
  have hg : HasDerivAt g (middleAverage Q p - tailLevel Q p i) 0 := by
    have hsum' := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
    have hpart := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_id (0 : ℝ)).const_add (total p))).const_mul (middleAverage Q p)
    have h := hsum'.sub hpart
    simp only [hsum, zero_sub, mul_neg, mul_one] at h
    change HasDerivAt g (-tailLevel Q p i - -middleAverage Q p) 0 at h
    convert h using 1
    ring
  have hderiv := (hg.congr_of_eventuallyEq hfg).deriv
  rw [hfmin.deriv_eq_zero] at hderiv
  linarith

end Basket
