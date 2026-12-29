import Mathlib
/-! # The orbit statistic of a free `ℤ/5`-action

For a map `f` with `f⁵ = id` and no fixed points of `f, …, f⁴` on an invariant set `X`, and a key `X → α` into a
linear order that is injective on `X`, the statistic `s(x) = −r (mod 5)`, where `f^r(x)` is the element of the orbit
with the smallest key, satisfies `s(f x) = s(x) + 1`; so `f` is a bijection between the fibres `s = v` and
`s = v + 1`. This is how the article reads Lemma `lem:free` as a statistic (Remark `rem:C125rule`, part `5 ∤ w`).
`s` is computable from the definition: `r` is the sum of the singleton of indices in `{0, …, 4}` where the minimum
is attained. -/
set_option linter.unusedSectionVars false

namespace OrbitStat

open Finset

variable {β α : Type*} [LinearOrder α] (f : β → β) (key : β → α)

/-- The smallest key on the orbit `x, f x, …, f⁴ x`. -/
def orbitMin (x : β) : α := ((range 5).image (fun r => key (f^[r] x))).min' (by simp)

/-- The indices `r < 5` where the smallest key is attained. -/
def argIdx (x : β) : Finset ℕ := (range 5).filter (fun r => key (f^[r] x) = orbitMin f key x)

/-- **The orbit statistic**: `−r (mod 5)`, `r` the position of the smallest key in the orbit. -/
def orbStat (x : β) : ZMod 5 := -(((argIdx f key x).sum id : ℕ) : ZMod 5)

variable {f key} {X : Set β}

/-- The hypotheses: `X` invariant, `f⁵ = id` and `f^r` without fixed points for `0 < r < 5` on `X`, key injective on
each orbit. -/
structure Free (f : β → β) (key : β → α) (X : Set β) : Prop where
  maps : ∀ x ∈ X, f x ∈ X
  five : ∀ x ∈ X, f^[5] x = x
  free : ∀ x ∈ X, ∀ r, 0 < r → r < 5 → f^[r] x ≠ x
  inj : ∀ x ∈ X, ∀ i j, key (f^[i] x) = key (f^[j] x) → f^[i] x = f^[j] x

lemma iter_mem (hF : Free f key X) {x : β} (hx : x ∈ X) (r : ℕ) : f^[r] x ∈ X := by
  induction r with
  | zero => exact hx
  | succ r ih => rw [Function.iterate_succ_apply']; exact hF.maps _ ih

lemma iter_mod (hF : Free f key X) {x : β} (hx : x ∈ X) (r : ℕ) : f^[r] x = f^[r % 5] x := by
  conv_lhs => rw [← Nat.mod_add_div r 5]
  rw [Function.iterate_add_apply]
  congr 1
  induction r / 5 with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hF.five x hx, ih]

lemma iter_inj (hF : Free f key X) {x : β} (hx : x ∈ X) {i j : ℕ} (hi : i < 5) (hj : j < 5)
    (h : f^[i] x = f^[j] x) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have e : f^[5 - j + i] x = x := by
      rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le, hF.five x hx]
    exact hF.free x hx (5 - j + i) (by omega) (by omega) e
  · have e : f^[5 - i + j] x = x := by
      rw [Function.iterate_add_apply, ← h, ← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, hF.five x hx]
    exact hF.free x hx (5 - i + j) (by omega) (by omega) e

lemma key_inj (hF : Free f key X) {x : β} (hx : x ∈ X) {i j : ℕ} (hi : i < 5) (hj : j < 5)
    (h : key (f^[i] x) = key (f^[j] x)) : i = j :=
  iter_inj hF hx hi hj (hF.inj x hx i j h)

lemma exists_argIdx (x : β) : ∃ r < 5, key (f^[r] x) = orbitMin f key x := by
  have h := min'_mem ((range 5).image (fun r => key (f^[r] x))) (by simp)
  obtain ⟨r, hr, e⟩ := mem_image.1 h
  exact ⟨r, mem_range.1 hr, e⟩

lemma argIdx_eq (hF : Free f key X) {x : β} (hx : x ∈ X) {r : ℕ} (hr : r < 5)
    (e : key (f^[r] x) = orbitMin f key x) : argIdx f key x = {r} := by
  ext i
  simp only [argIdx, mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨hi, ei⟩; exact key_inj hF hx hi hr (ei.trans e.symm)
  · rintro rfl; exact ⟨hr, e⟩

lemma orbitMin_f (hF : Free f key X) {x : β} (hx : x ∈ X) : orbitMin f key (f x) = orbitMin f key x := by
  unfold orbitMin
  congr 1
  ext a
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(r + 1) % 5, Nat.mod_lt _ (by norm_num), ?_⟩
    rw [← iter_mod hF hx, Function.iterate_succ_apply]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(r + 4) % 5, Nat.mod_lt _ (by norm_num), ?_⟩
    rw [← Function.iterate_succ_apply, iter_mod hF hx (Nat.succ _)]
    congr 2
    omega

/-- **`s(f x) = s(x) + 1`**. -/
theorem orbStat_f (hF : Free f key X) {x : β} (hx : x ∈ X) : orbStat f key (f x) = orbStat f key x + 1 := by
  obtain ⟨r, hr, e⟩ := exists_argIdx (f := f) (key := key) x
  have hfx := hF.maps x hx
  have e' : key (f^[(r + 4) % 5] (f x)) = orbitMin f key (f x) := by
    rw [orbitMin_f hF hx, ← Function.iterate_succ_apply, iter_mod hF hx (Nat.succ _), ← e]
    congr 2
    omega
  rw [orbStat, orbStat, argIdx_eq hF hfx (Nat.mod_lt _ (by norm_num)) e', argIdx_eq hF hx hr e, sum_singleton,
    sum_singleton, id, id]
  have h5 : (((r + 4) % 5 : ℕ) : ZMod 5) = (r : ZMod 5) + 4 := by
    rw [ZMod.natCast_mod]; push_cast; ring
  rw [h5]
  have : (4 : ZMod 5) = -1 := by decide
  rw [this]; ring

lemma orbStat_iter (hF : Free f key X) {x : β} (hx : x ∈ X) (r : ℕ) :
    orbStat f key (f^[r] x) = orbStat f key x + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', orbStat_f hF (iter_mem hF hx r), ih]
    push_cast; ring

/-- **The fibres of the orbit statistic are in bijection**: `f` maps `{s = v}` onto `{s = v + 1}`. -/
def fibreShift (hF : Free f key X) (v : ZMod 5) :
    {x : β // x ∈ X ∧ orbStat f key x = v} ≃ {x : β // x ∈ X ∧ orbStat f key x = v + 1} where
  toFun x := ⟨f x.1, hF.maps _ x.2.1, by rw [orbStat_f hF x.2.1, x.2.2]⟩
  invFun x := ⟨f^[4] x.1, iter_mem hF x.2.1 4, by
    rw [orbStat_iter hF x.2.1, x.2.2]; push_cast
    have : (1 : ZMod 5) + 4 = 0 := by decide
    rw [add_assoc, this, add_zero]⟩
  left_inv x := by
    apply Subtype.ext
    simp only
    rw [← Function.iterate_succ_apply f 4, hF.five _ x.2.1]
  right_inv x := by
    apply Subtype.ext
    simp only
    rw [← Function.iterate_succ_apply' f 4, hF.five _ x.2.1]

/-- Two orbits with the same keys have the same statistic. -/
lemma orbStat_congr {γ : Type*} {g : γ → γ} {key' : γ → α} {x : β} {y : γ}
    (h : ∀ r, key (f^[r] x) = key' (g^[r] y)) : orbStat f key x = orbStat g key' y := by
  unfold orbStat argIdx orbitMin
  simp_rw [h]

/-- Any two fibres are in bijection (iterate `fibreShift`). -/
noncomputable def fibreEquiv (hF : Free f key X) (v w : ZMod 5) :
    {x : β // x ∈ X ∧ orbStat f key x = v} ≃ {x : β // x ∈ X ∧ orbStat f key x = w} := by
  have step : ∀ k : ℕ, Nonempty ({x : β // x ∈ X ∧ orbStat f key x = v} ≃
      {x : β // x ∈ X ∧ orbStat f key x = v + k}) := by
    intro k
    induction k with
    | zero => exact ⟨(Equiv.refl _).trans (Equiv.subtypeEquivRight (by simp))⟩
    | succ k ih =>
      obtain ⟨e⟩ := ih
      exact ⟨(e.trans (fibreShift hF _)).trans (Equiv.subtypeEquivRight (by intro x; push_cast; ring_nf))⟩
  have hk : v + (((w - v).val : ℕ) : ZMod 5) = w := by rw [ZMod.natCast_zmod_val]; ring
  exact (Classical.choice (step (w - v).val)).trans (Equiv.subtypeEquivRight (by intro x; rw [hk]))

end OrbitStat
