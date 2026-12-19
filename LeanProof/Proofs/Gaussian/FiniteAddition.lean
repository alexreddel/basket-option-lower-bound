import LeanProof.Proofs.Gaussian.Addition

/-! The finite-input form of Gaussian addition. -/

noncomputable section

open Set
open scoped BigOperators

namespace Basket

def gaussianDomain (n : ℕ) : Set (Vec n) := {x | (∑ i, Phi (x i)) < 1}

def gaussianSum {n : ℕ} (x : Vec n) : ℝ := Z (∑ i, Phi (x i))

private theorem gaussianFinite_two : StrictConvexOn ℝ (gaussianDomain 2) gaussianSum := by
  have hdom (x : Vec 2) : x ∈ gaussianDomain 2 ↔ (x 0, x 1) ∈ {y : ℝ × ℝ | y.1 + y.2 < 0} := by
    change (∑ i, Phi (x i)) < 1 ↔ x 0 + x 1 < 0
    rw [Fin.sum_univ_two]
    exact Phi_pair_lt_one_iff _ _
  have hfun (x : Vec 2) : gaussianSum x = Z (Phi (x 0) + Phi (x 1)) := by
    simp [gaussianSum, Fin.sum_univ_two]
  obtain ⟨hc, hs⟩ := gaussianAddition
  constructor
  · intro x hx y hy a b ha hb hab
    exact (hdom _).2 (hc ((hdom x).1 hx) ((hdom y).1 hy) ha hb hab)
  · intro x hx y hy hxy a b ha hb hab
    have hij : (x 0, x 1) ≠ (y 0, y 1) := by
      intro h
      apply hxy
      funext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    simp only [hfun]
    exact hs ((hdom x).1 hx) ((hdom y).1 hy) hij ha hb hab

private theorem gaussianFinite_succ {n : ℕ} (hn : 0 < n)
    (hind : StrictConvexOn ℝ (gaussianDomain n) gaussianSum) :
    StrictConvexOn ℝ (gaussianDomain (n + 1)) gaussianSum := by
  let rest (x : Vec (n + 1)) : Vec n := fun i => x i.succ
  let F (x : Vec (n + 1)) : ℝ × ℝ := (gaussianSum (rest x), x 0)
  let H (y : ℝ × ℝ) : ℝ := Z (Phi y.1 + Phi y.2)
  let D : Set (ℝ × ℝ) := {y | y.1 + y.2 < 0}
  have hsplit (x : Vec (n + 1)) :
      (∑ i, Phi (x i)) = Phi (x 0) + (∑ i, Phi (rest x i)) :=
    Fin.sum_univ_succ _
  have hsum (x : Vec n) (hx : x ∈ gaussianDomain n) : (∑ i, Phi (x i)) ∈ Ioo (0 : ℝ) 1 := by
    let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact ⟨Finset.sum_pos (fun i _ => Phi_pos (x i)) Finset.univ_nonempty, hx⟩
  have hrest (x : Vec (n + 1)) (hx : x ∈ gaussianDomain (n + 1)) : rest x ∈ gaussianDomain n := by
    change (∑ i, Phi (x i)) < 1 at hx
    rw [hsplit] at hx
    change (∑ i, Phi (rest x i)) < 1
    linarith [Phi_pos (x 0)]
  have hpair (x : Vec (n + 1)) (hx : rest x ∈ gaussianDomain n) :
      x ∈ gaussianDomain (n + 1) ↔ F x ∈ D := by
    change (∑ i, Phi (x i)) < 1 ↔ gaussianSum (rest x) + x 0 < 0
    rw [← Phi_pair_lt_one_iff, gaussianSum, Phi_Z (hsum _ hx), hsplit, add_comm]
  have hvalue (x : Vec (n + 1)) (hx : rest x ∈ gaussianDomain n) : gaussianSum x = H (F x) := by
    change Z (∑ i, Phi (x i)) = Z (Phi (Z (∑ i, Phi (rest x i))) + Phi (x 0))
    rw [Phi_Z (hsum _ hx), hsplit, add_comm]
  have hmix {x y : Vec (n + 1)} {a b : ℝ} :
      rest (a • x + b • y) = a • rest x + b • rest y := rfl
  have hconv (x y : Vec (n + 1)) (hx : x ∈ gaussianDomain (n + 1))
      (hy : y ∈ gaussianDomain (n + 1)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      a • x + b • y ∈ gaussianDomain (n + 1) := by
    have hrx := hrest x hx
    have hry := hrest y hy
    have hr : rest (a • x + b • y) ∈ gaussianDomain n := by
      rw [hmix]
      exact hind.1 hrx hry ha hb hab
    have hF := gaussianAddition.1 ((hpair x hrx).1 hx) ((hpair y hry).1 hy) ha hb hab
    have hbound := hind.convexOn.2 hrx hry ha hb hab
    apply (hpair _ hr).2
    change gaussianSum (rest (a • x + b • y)) + (a * x 0 + b * y 0) < 0
    rw [hmix]
    change a * gaussianSum (rest x) + b * gaussianSum (rest y) + (a * x 0 + b * y 0) < 0 at hF
    change gaussianSum (a • rest x + b • rest y) ≤
      a * gaussianSum (rest x) + b * gaussianSum (rest y) at hbound
    linarith
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    exact hconv x y hx hy a b ha hb hab
  intro x hx y hy hxy a b ha hb hab
  have hrx := hrest x hx
  have hry := hrest y hy
  have hr := hrest _ (hconv x y hx hy a b ha.le hb.le hab)
  have hFx := (hpair x hrx).1 hx
  have hFy := (hpair y hry).1 hy
  have hFmid := gaussianAddition.1 hFx hFy ha.le hb.le hab
  have hFactual := (hpair _ hr).1 (hconv x y hx hy a b ha.le hb.le hab)
  let S := a • F x + b • F y
  let R := F (a • x + b • y)
  have hle : R.1 ≤ S.1 := by
    change gaussianSum (rest (a • x + b • y)) ≤ a * gaussianSum (rest x) + b * gaussianSum (rest y)
    rw [hmix]
    exact hind.convexOn.2 hrx hry ha.le hb.le hab
  have he : R.2 = S.2 := rfl
  rw [hvalue _ hr, hvalue x hrx, hvalue y hry]
  have hprobs (z : ℝ × ℝ) (hz : z ∈ D) : Phi z.1 + Phi z.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨add_pos (Phi_pos _) (Phi_pos _), (Phi_pair_lt_one_iff _ _).2 hz⟩
  by_cases hFxy : F x = F y
  · have hrxy : rest x ≠ rest y := by
      intro h
      apply hxy
      funext i
      refine Fin.cases ?_ (fun j => congrFun h j) i
      exact congrArg Prod.snd hFxy
    have hlt : R.1 < S.1 := by
      change gaussianSum (rest (a • x + b • y)) < a * gaussianSum (rest x) + b * gaussianSum (rest y)
      rw [hmix]
      exact hind.2 hrx hry hrxy ha hb hab
    have hH : H R < H S := strictMonoOn_Z (hprobs R hFactual) (hprobs S hFmid)
      (add_lt_add_of_lt_of_le (strictMono_Phi hlt) (by rw [he]))
    have hlast := gaussianAddition.convexOn.2 hFx hFy ha.le hb.le hab
    exact hH.trans_le hlast
  · have hH : H R ≤ H S := strictMonoOn_Z.monotoneOn (hprobs R hFactual) (hprobs S hFmid)
      (add_le_add (strictMono_Phi.monotone hle) (by rw [he]))
    exact hH.trans_lt (gaussianAddition.2 hFx hFy hFxy ha hb hab)

/-- Gaussian addition is strictly convex for every finite number of inputs of at least two. -/
theorem gaussianAddition_fin (n : ℕ) (hn : 2 ≤ n) :
    StrictConvexOn ℝ (gaussianDomain n) gaussianSum := by
  induction n, hn using Nat.le_induction with
  | base => exact gaussianFinite_two
  | succ n hn ih => exact gaussianFinite_succ (by omega) ih

/-- For one input Gaussian addition is affine. For two or more it is convex. -/
theorem gaussianAddition_convex (n : ℕ) (hn : 1 ≤ n) :
    ConvexOn ℝ (gaussianDomain n) gaussianSum := by
  by_cases h : 2 ≤ n
  · exact (gaussianAddition_fin n h).convexOn
  · have he : n = 1 := by omega
    subst n
    have hd : gaussianDomain 1 = univ := by
      ext x
      simp [gaussianDomain, Fin.sum_univ_one, Phi_lt_one]
    have hf : (gaussianSum : Vec 1 → ℝ) = fun x => x 0 := by
      funext x
      simp [gaussianSum, Fin.sum_univ_one, Z_Phi]
    rw [hd, hf]
    exact ⟨convex_univ, fun x _ y _ a b _ _ _ => le_rfl⟩

end Basket
