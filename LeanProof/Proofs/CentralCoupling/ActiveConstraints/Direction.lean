import LeanProof.Proofs.Gaussian.FiniteAddition
import LeanProof.Proofs.Attainment.Cuts

/-! The finite simplex minimizer used to choose endpoint directions. -/

noncomputable section

open Filter Set
open scoped BigOperators Topology

set_option maxHeartbeats 1600000

namespace Basket

variable {n : ℕ}

def supportedSimplex (J : Finset (Fin n)) : Set (Vec n) :=
  {c | (∀ i, 0 ≤ c i) ∧ total c = 1 ∧ (∀ i ∉ J, c i = 0)}

theorem supportedSimplex_le_one {J : Finset (Fin n)} {c : Vec n}
    (hc : c ∈ supportedSimplex J) (i : Fin n) : c i ≤ 1 := by
  rw [← hc.2.1]
  exact Finset.single_le_sum (fun j _ => hc.1 j) (Finset.mem_univ i)

theorem isCompact_supportedSimplex (J : Finset (Fin n)) :
    IsCompact (supportedSimplex J) := by
  have hclosed : IsClosed (supportedSimplex J) := by
    have heq : supportedSimplex J =
        Ici (0 : Vec n) ∩ (total : Vec n → ℝ) ⁻¹' {1} ∩
          ⋂ i : Fin n, ⋂ _ : i ∉ J, (fun c : Vec n => c i) ⁻¹' {0} := by
      ext c
      simp only [supportedSimplex, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_preimage,
        mem_singleton_iff, mem_iInter]
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    have htotal : Continuous (total : Vec n → ℝ) := by
      unfold total
      exact continuous_finsetSum _ (fun i _ => continuous_apply i)
    rw [heq]
    exact (isClosed_Ici.inter (isClosed_singleton.preimage htotal)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_singleton.preimage (continuous_apply i))
  have hsub : supportedSimplex J ⊆ Icc (0 : Vec n) 1 :=
    fun _ hc => ⟨hc.1, supportedSimplex_le_one hc⟩
  exact IsCompact.of_isClosed_subset isCompact_Icc hclosed hsub

def directionQuadratic (a b c : Vec n) : ℝ :=
  ∑ i, (a i * c i ^ 2 - b i * (1 - c i) ^ 2)

def directionGradient (a b c : Vec n) (j : Fin n) : ℝ :=
  a j * c j - ∑ i ∈ Finset.univ.erase j, b i * (1 - c i)

theorem exists_directionQuadratic_minimizer {J : Finset (Fin n)} (hne : J.Nonempty)
    (a b : Vec n) : ∃ c ∈ supportedSimplex J, IsMinOn (directionQuadratic a b) (supportedSimplex J) c := by
  have hc : Continuous (directionQuadratic a b) := by
    refine continuous_finsetSum _ ?_
    intro i _
    exact (continuous_const.mul ((continuous_apply i).pow 2)).sub
      (continuous_const.mul ((continuous_const.sub (continuous_apply i)).pow 2))
  have hmem : (supportedSimplex J).Nonempty := by
    obtain ⟨j, hj⟩ := hne
    let c : Vec n := fun i => if i = j then 1 else 0
    refine ⟨c, ⟨fun i => ?_, ?_, fun i hi => ?_⟩⟩
    · dsimp [c]
      split <;> norm_num
    · simp [total, c]
    · have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp [c, hne]
  exact (isCompact_supportedSimplex J).exists_isMinOn hmem hc.continuousOn

private def transferDirection (c : Vec n) (j k : Fin n) (t : ℝ) : Vec n :=
  fun i => c i + (if i = k then t else 0) - (if i = j then t else 0)

private theorem transferDirection_mem {J : Finset (Fin n)} {c : Vec n}
    (hc : c ∈ supportedSimplex J) {j k : Fin n} (hj : j ∈ J) (hk : k ∈ J)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ c j) :
    transferDirection c j k t ∈ supportedSimplex J := by
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · unfold transferDirection
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl]
      split <;> linarith [hc.1 j]
    · rw [ite_eq_right hij, sub_zero]
      split <;> linarith [hc.1 i]
  · unfold total transferDirection
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_eq_left (show True from trivial)]
    have hsum : (∑ i, c i) = 1 := hc.2.1
    linarith
  · have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
    have hik : i ≠ k := fun h => hi (h.symm ▸ hk)
    rw [transferDirection, ite_eq_right hik, ite_eq_right hij, add_zero, sub_zero]
    exact hc.2.2 i hi

private theorem directionQuadratic_transfer (a b c : Vec n) {j k : Fin n} (hjk : j ≠ k) (t : ℝ) :
    directionQuadratic a b (transferDirection c j k t) - directionQuadratic a b c =
      t * (2 * (directionGradient a b c k - directionGradient a b c j) +
        (a k + a j - b k - b j) * t) := by
  have hsplit (f : Fin n → ℝ) : (∑ i, f i) =
      (∑ i ∈ (Finset.univ.erase j).erase k, f i) + f k + f j := by
    conv_lhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  have hj (i : Fin n) (hi : i ∈ (Finset.univ.erase j).erase k) : i ≠ j :=
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
  have hk (i : Fin n) (hi : i ∈ (Finset.univ.erase j).erase k) : i ≠ k :=
    Finset.ne_of_mem_erase hi
  unfold directionQuadratic
  rw [hsplit, hsplit (fun i => a i * c i ^ 2 - b i * (1 - c i) ^ 2)]
  have heq :
      (∑ i ∈ (Finset.univ.erase j).erase k,
        (a i * transferDirection c j k t i ^ 2 - b i * (1 - transferDirection c j k t i) ^ 2)) =
      ∑ i ∈ (Finset.univ.erase j).erase k, (a i * c i ^ 2 - b i * (1 - c i) ^ 2) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [transferDirection, hj i hi, hk i hi]
  rw [heq]
  simp only [transferDirection, ite_true, ite_eq_right hjk, ite_eq_right hjk.symm,
    sub_zero, add_zero, directionGradient, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  ring

/-- The endpoint directional scores are minimal at positive coordinates of a minimizing vector. -/
theorem directionGradient_le_of_min {J : Finset (Fin n)} {a b c : Vec n}
    (hc : c ∈ supportedSimplex J) (hmin : IsMinOn (directionQuadratic a b) (supportedSimplex J) c)
    {j k : Fin n} (hj : 0 < c j) (hk : k ∈ J) :
    directionGradient a b c j ≤ directionGradient a b c k := by
  by_cases hjk : j = k
  · rw [hjk]
  have hjJ : j ∈ J := by
    by_contra hjn
    exact hj.ne' (hc.2.2 j hjn)
  by_contra! hlt
  let m := 2 * (directionGradient a b c k - directionGradient a b c j)
  let B := a k + a j - b k - b j
  have hm : m < 0 := mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hlt)
  have hcont : Continuous (fun t : ℝ => m + B * t) := by fun_prop
  have hnhood : ∀ᶠ t in 𝓝[>] (0 : ℝ), m + B * t < 0 := by
    have ht : Tendsto (fun t : ℝ => m + B * t) (𝓝[>] (0 : ℝ)) (𝓝 m) := by
      have hat : ContinuousWithinAt (fun t : ℝ => m + B * t) (Ioi 0) 0 :=
        hcont.continuousAt.continuousWithinAt
      simpa only [ContinuousWithinAt, mul_zero, add_zero] using hat
    exact ht.eventually_lt_const hm
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (c j) := Ioo_mem_nhdsGT hj
  obtain ⟨t, ht, hneg⟩ := (hsmall.and hnhood).exists
  have hq : transferDirection c j k t ∈ supportedSimplex J :=
    transferDirection_mem hc hjJ hk ht.1.le ht.2.le
  have hdiff := directionQuadratic_transfer a b c hjk t
  have hn := mul_neg_of_pos_of_neg ht.1 hneg
  exact hn.not_ge (hdiff ▸ sub_nonneg.mpr (hmin hq))

theorem directionGradient_eq_of_min {J : Finset (Fin n)} {a b c : Vec n}
    (hc : c ∈ supportedSimplex J) (hmin : IsMinOn (directionQuadratic a b) (supportedSimplex J) c)
    {j k : Fin n} (hj : 0 < c j) (hk : 0 < c k) :
    directionGradient a b c j = directionGradient a b c k := by
  have hmem {i : Fin n} (hi : 0 < c i) : i ∈ J := by
    by_contra hin
    exact hi.ne' (hc.2.2 i hin)
  exact (directionGradient_le_of_min hc hmin hj (hmem hk)).antisymm
    (directionGradient_le_of_min hc hmin hk (hmem hj))

theorem directionGradient_cases {J : Finset (Fin n)} {a b c : Vec n}
    (hc : c ∈ supportedSimplex J) (hmin : IsMinOn (directionQuadratic a b) (supportedSimplex J) c) :
    (∀ j ∈ J, 0 < directionGradient a b c j) ∨
      (∀ j, 0 < c j → directionGradient a b c j ≤ 0) := by
  by_cases h : ∃ j, 0 < c j ∧ 0 < directionGradient a b c j
  · obtain ⟨j, hj, hd⟩ := h
    exact Or.inl fun k hk => hd.trans_le (directionGradient_le_of_min hc hmin hj hk)
  · exact Or.inr fun j hj => le_of_not_gt fun hpos => h ⟨j, hj, hpos⟩

theorem exists_pos_direction_coordinate {J : Finset (Fin n)} {c : Vec n}
    (hc : c ∈ supportedSimplex J) : ∃ i, 0 < c i := by
  by_contra! h
  have hzero (i : Fin n) : c i = 0 := (h i).antisymm (hc.1 i)
  have ht := hc.2.1
  simp only [total, hzero, Finset.sum_const_zero, zero_ne_one] at ht

theorem exists_pos_endpoint_velocity {J : Finset (Fin n)} {a b c : Vec n}
    (hc : c ∈ supportedSimplex J) (ha : ∀ j ∈ J, 0 < a j)
    (hbad : ∀ j, 0 < c j → directionGradient a b c j ≤ 0) :
    ∃ i, 0 < b i * (1 - c i) := by
  obtain ⟨j, hj⟩ := exists_pos_direction_coordinate hc
  have hjJ : j ∈ J := by
    by_contra hn
    exact hj.ne' (hc.2.2 j hn)
  have hd := hbad j hj
  unfold directionGradient at hd
  have hpos : 0 < a j * c j := mul_pos (ha j hjJ) hj
  by_contra h
  have hnot : ∀ i, b i * (1 - c i) ≤ 0 := by simpa only [not_exists, not_lt] using h
  have hn : (∑ i ∈ Finset.univ.erase j, b i * (1 - c i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => hnot i
  linarith

theorem exists_other_pos_direction_coordinate {J : Finset (Fin n)} {c : Vec n}
    (hc : c ∈ supportedSimplex J) {i : Fin n} (hi : c i < 1) :
    ∃ j ≠ i, 0 < c j := by
  by_contra! hn
  have hz : (∑ j ∈ Finset.univ.erase i, c j) = 0 :=
    Finset.sum_eq_zero fun j hj => (hn j (Finset.ne_of_mem_erase hj)).antisymm (hc.1 j)
  have ht := hc.2.1
  unfold total at ht
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hz, zero_add] at ht
  linarith

private theorem continuous_directionGradient (a b : Vec n) (j : Fin n) :
    Continuous (fun c => directionGradient a b c j) := by
  unfold directionGradient
  refine (continuous_const.mul (continuous_apply j)).sub ?_
  exact continuous_finsetSum (Finset.univ.erase j) fun i _ =>
    continuous_const.mul (continuous_const.sub (continuous_apply i))

/-- Mixing toward positive weights on the active rows preserves any strict finite-row inequalities. -/
theorem exists_positive_supported_direction {J J₀ : Finset (Fin n)} (hsub : J₀ ⊆ J)
    {a b c d : Vec n} (hc : c ∈ supportedSimplex J₀) (hd : d ∈ supportedSimplex J)
    (hdpos : ∀ j ∈ J, 0 < d j)
    (hstrict : ∀ j ∈ J₀, 0 < directionGradient a b c j) :
    ∃ w ∈ supportedSimplex J, (∀ j ∈ J, 0 < w j) ∧
      ∀ j ∈ J₀, 0 < directionGradient a b w j := by
  let w (t : ℝ) : Vec n := fun j => (1 - t) * c j + t * d j
  have hw : Continuous w := by
    refine continuous_pi fun j => ?_
    change Continuous (fun t : ℝ => (1 - t) * c j + t * d j)
    fun_prop
  have hw₀ : w 0 = c := by ext j; simp [w]
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j ∈ J₀, 0 < directionGradient a b (w t) j := by
    rw [eventually_all_finset]
    intro j hj
    have hm : Continuous (fun t => directionGradient a b (w t) j) :=
      (continuous_directionGradient a b j).comp hw
    have ht : Tendsto (fun t => directionGradient a b (w t) j) (𝓝[>] (0 : ℝ))
        (𝓝 (directionGradient a b c j)) := by
      have hat : ContinuousWithinAt (fun t => directionGradient a b (w t) j) (Ioi 0) 0 :=
        hm.continuousAt.continuousWithinAt
      simpa only [ContinuousWithinAt, hw₀] using hat
    exact ht.eventually_const_lt (hstrict j hj)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, ht'⟩ := (hsmall.and hnear).exists
  refine ⟨w t, ⟨fun j => ?_, ?_, fun j hj => ?_⟩, fun j hj => ?_, ht'⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (hc.1 j)) (mul_nonneg ht.1.le (hd.1 j))
  · unfold total w
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change (1 - t) * total c + t * total d = 1
    rw [hc.2.1, hd.2.1]
    ring
  · simp only [w, hc.2.2 j (fun hj' => hj (hsub hj')), hd.2.2 j hj, mul_zero, add_zero]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (hc.1 j))
      (mul_pos ht.1 (hdpos j hj))

/-- Probability path whose initial velocity is the prescribed nonnegative vector. -/
def directionPath (p u : Vec n) (t : ℝ) : Vec n :=
  fun i => Phi (Z (p i) + t * (u i / phi (Z (p i))))

theorem directionPath_zero {p : Vec n} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (u : Vec n) :
    directionPath p u 0 = p := by
  ext i
  simp [directionPath, Phi_Z (hp i)]

theorem continuous_directionPath (p u : Vec n) : Continuous (directionPath p u) := by
  apply continuous_pi fun i => ?_
  exact continuous_Phi.comp (by
    change Continuous (fun t : ℝ => Z (p i) + t * (u i / phi (Z (p i))))
    fun_prop)

def directionVelocity (p u : Vec n) (t : ℝ) : Vec n :=
  fun i => phi (Z (p i) + t * (u i / phi (Z (p i)))) * (u i / phi (Z (p i)))

theorem directionPath_hasDerivAt (p u : Vec n) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun t => directionPath p u t i) (directionVelocity p u t i) t := by
  have h := ((hasDerivAt_id t).mul_const (u i / phi (Z (p i)))).const_add (Z (p i))
  simpa only [directionPath, directionVelocity, Function.comp_def, id_eq, one_mul] using
    (hasDerivAt_Phi (Z (p i) + t * (u i / phi (Z (p i))))).comp t h

theorem continuous_directionVelocity (p u : Vec n) (i : Fin n) :
    Continuous (fun t => directionVelocity p u t i) := by
  refine (continuous_phi.comp ?_).mul continuous_const
  change Continuous (fun t : ℝ => Z (p i) + t * (u i / phi (Z (p i))))
  fun_prop

theorem directionPath_hasDerivAt_zero (p u : Vec n) (i : Fin n) :
    HasDerivAt (fun t => directionPath p u t i) (u i) 0 := by
  have he : phi (Z (p i)) * (u i / phi (Z (p i))) = u i := by
    rw [mul_comm, div_mul_cancel₀ _ (phi_pos _).ne']
  simpa only [directionVelocity, zero_mul, add_zero, he] using directionPath_hasDerivAt p u 0 i

theorem directionPath_mono (p : Vec n) {u : Vec n} (hu : ∀ i, 0 ≤ u i) :
    Monotone (directionPath p u) := by
  intro s t hst i
  exact strictMono_Phi.monotone
    (add_le_add_right (mul_le_mul_of_nonneg_right hst (div_nonneg (hu i) (phi_pos _).le)) _)

theorem total_directionPath_strictMono (p : Vec n) {u : Vec n} (hu : ∀ i, 0 ≤ u i)
    (hmove : ∃ i, 0 < u i) : StrictMono (fun t => total (directionPath p u t)) := by
  intro s t hst
  apply Finset.sum_lt_sum (fun i _ => directionPath_mono p hu hst.le i)
  obtain ⟨i, hi⟩ := hmove
  refine ⟨i, Finset.mem_univ i, strictMono_Phi ?_⟩
  exact add_lt_add_right (mul_lt_mul_of_pos_right hst (div_pos hi (phi_pos _))) _

/-- The moving ranks hit total mass one at a unique positive time. -/
theorem exists_directionPath_stop (hn : 2 ≤ n) {p u : Vec n}
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hstart : total p < 1)
    (hu : ∀ i, 0 ≤ u i) (hmove : ∃ i, 0 < u i) :
    ∃! t : ℝ, 0 < t ∧ total (directionPath p u t) = 1 := by
  let F : ℝ → ℝ := fun t => total (directionPath p u t)
  obtain ⟨i, hi⟩ := hmove
  have he : (Finset.univ.erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj⟩ := he
  have ht : Tendsto (fun t : ℝ => directionPath p u t i) atTop (𝓝 1) :=
    tendsto_Phi_atTop.comp (tendsto_atTop_add_const_left atTop (Z (p i))
      (tendsto_id.atTop_mul_const (div_pos hi (phi_pos _))))
  have hthreshold : 1 - p j < 1 := sub_lt_self 1 (hp j).1
  obtain ⟨t, ht₀, ht₁⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually_const_lt hthreshold)).exists
  have hsum : 1 < F t := by
    have hj' : p j ≤ directionPath p u t j := by
      conv_lhs => rw [← directionPath_zero hp u]
      exact directionPath_mono p hu ht₀.le j
    have hj'' : directionPath p u t j ≤ ∑ k ∈ Finset.univ.erase i, directionPath p u t k :=
      Finset.single_le_sum (fun k _ => (Phi_pos _).le) hj
    unfold F total
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    linarith
  have hFcont : Continuous F := by
    unfold F total
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_directionPath p u)
  have hFstrict : StrictMono F := total_directionPath_strictMono p hu ⟨i, hi⟩
  have hzero : F 0 < 1 := by
    unfold F
    rwa [directionPath_zero hp u]
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc ht₀.le hFcont.continuousOn
    (show (1 : ℝ) ∈ Icc (F 0) (F t) from ⟨hzero.le, hsum.le⟩)
  have hspos : 0 < s := hs.1.lt_of_ne (fun h => hzero.ne ((congrArg F h).trans heq))
  exact ⟨s, ⟨hspos, heq⟩, fun y hy => hFstrict.injective (hy.2.trans heq.symm)⟩


theorem hasDerivAt_directionLowerScore_zero {p u : Vec n}
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (j : Fin n)
    (hq : lowerRank p j ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => Z (lowerRank (directionPath p u t) j))
      (lowerRank u j / phi (Z (lowerRank p j))) 0 := by
  have hq' : lowerRank (directionPath p u 0) j ∈ Ioo (0 : ℝ) 1 := by
    rwa [directionPath_zero hp]
  have hderiv : HasDerivAt (fun t => lowerRank (directionPath p u t) j) (lowerRank u j) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ.erase j) fun i _ => directionPath_hasDerivAt_zero p u i
  have hd := (hasDerivAt_Z hq').comp 0 hderiv
  simpa only [Function.comp_def, directionPath_zero hp, div_eq_mul_inv, mul_comm] using hd

/-- The Gaussian score of the sum of the other moving ranks is strictly convex when
another coordinate has a nonzero velocity. -/
theorem strictConvexOn_directionLowerScore (hn : 3 ≤ n) (p u : Vec n) (j : Fin n)
    (hmove : ∃ i ≠ j, u i ≠ 0) :
    StrictConvexOn ℝ {t : ℝ | lowerRank (directionPath p u t) j < 1}
      (fun t => Z (lowerRank (directionPath p u t) j)) := by
  let A := Finset.univ.erase j
  let e := (Fintype.equivFin (↥A)).symm
  let score (t : ℝ) : Vec (Fintype.card (↥A)) :=
    fun i => Z (p (e i)) + t * (u (e i) / phi (Z (p (e i))))
  have hc : Fintype.card (↥A) = n - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  have hvec (r : Vec n) : (∑ i, r (e i)) = lowerRank r j := by
    rw [e.sum_comp (fun k => r k.1)]
    exact Finset.sum_attach _ _
  have hmem (t : ℝ) : t ∈ {t : ℝ | lowerRank (directionPath p u t) j < 1} ↔
      score t ∈ gaussianDomain (Fintype.card (↥A)) := by
    change lowerRank (directionPath p u t) j < 1 ↔ (∑ i, Phi (score t i)) < 1
    rw [← hvec (directionPath p u t)]
    rfl
  have hvalue (t : ℝ) : Z (lowerRank (directionPath p u t) j) = gaussianSum (score t) := by
    rw [← hvec (directionPath p u t)]
    rfl
  have hline (s t a b : ℝ) (hab : a + b = 1) :
      score (a • s + b • t) = a • score s + b • score t := by
    ext i
    change Z (p (e i)) + (a * s + b * t) * (u (e i) / phi (Z (p (e i)))) =
      a * (Z (p (e i)) + s * (u (e i) / phi (Z (p (e i))))) +
        b * (Z (p (e i)) + t * (u (e i) / phi (Z (p (e i)))))
    linear_combination -Z (p (e i)) * hab
  have hsc : Function.Injective score := by
    obtain ⟨i, hij, hi⟩ := hmove
    let k : ↥A := ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩
    intro s t hst
    have heq := congrFun hst (e.symm k)
    dsimp only [score] at heq
    simp only [e.apply_symm_apply] at heq
    have hslope : u i / phi (Z (p i)) ≠ 0 := div_ne_zero hi (phi_pos _).ne'
    exact (mul_left_inj' hslope).1 (add_left_cancel heq)
  have hG := gaussianAddition_fin (Fintype.card (↥A)) (by omega)
  constructor
  · intro s hs t ht a b ha hb hab
    rw [hmem, hline s t a b hab]
    exact hG.1 ((hmem s).1 hs) ((hmem t).1 ht) ha hb hab
  · intro s hs t ht hst a b ha hb hab
    simp only [hvalue, hline s t a b hab]
    exact hG.2 ((hmem s).1 hs) ((hmem t).1 ht) (hsc.ne hst) ha hb hab

end Basket
