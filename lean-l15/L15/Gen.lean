import Mathlib
import L15Fast.Gen
/-! # L15: correctness of the generator and of its fold -/
namespace L15

theorem mem_loopL (g : Nat → Nat → List (List Nat)) (rem : Nat) (l : List Nat) :
    ∀ p, l ∈ loopL g rem p ↔ ∃ q, 1 ≤ q ∧ q ≤ p ∧ ∃ t, t ∈ g (rem - q) q ∧ l = q :: t
  | 0 => by simp [loopL]
  | p + 1 => by
    rw [loopL, List.mem_append, mem_loopL g rem l p, List.mem_map]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨q, h1, h2, t, ht, rfl⟩)
      · exact ⟨p + 1, by omega, le_rfl, t, ht, rfl⟩
      · exact ⟨q, h1, by omega, t, ht, rfl⟩
    · rintro ⟨q, h1, h2, t, ht, rfl⟩
      by_cases hq : q = p + 1
      · subst hq; exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr ⟨q, h1, by omega, t, ht, rfl⟩

/-- A partition of `rem` into parts `≤ maxp`, largest first. -/
def IsPart (rem maxp : Nat) (l : List Nat) : Prop :=
  l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ maxp) ∧ l.sum = rem

theorem mem_gen : ∀ f rem maxp, rem ≤ f → ∀ l, l ∈ gen f rem maxp ↔ IsPart rem maxp l
  | 0, rem, maxp, h, l => by
    have : rem = 0 := by omega
    subst this
    simp only [gen, ite_true, List.mem_singleton, IsPart]
    constructor
    · rintro rfl; simp
    · rintro ⟨-, hx, hs⟩
      cases l with
      | nil => rfl
      | cons a t => have := (hx a (by simp)).1; simp at hs; omega
  | f + 1, rem, maxp, h, l => by
    by_cases h0 : rem = 0
    · subst h0
      simp only [gen, ite_true, List.mem_singleton, IsPart]
      constructor
      · rintro rfl; simp
      · rintro ⟨-, hx, hs⟩
        cases l with
        | nil => rfl
        | cons a t => have := (hx a (by simp)).1; simp at hs; omega
    rw [gen, if_neg h0, mem_loopL]
    constructor
    · rintro ⟨q, h1, h2, t, ht, rfl⟩
      rw [mem_gen f (rem - q) q (by omega)] at ht
      obtain ⟨hp, hx, hs⟩ := ht
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx' => (hx x hx').2, hp⟩, ?_, ?_⟩
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact ⟨h1, by omega⟩
        · exact ⟨(hx x hx').1, by have := (hx x hx').2; omega⟩
      · simp only [List.sum_cons, hs]; omega
    · rintro ⟨hp, hx, hs⟩
      cases l with
      | nil => simp at hs; omega
      | cons q t =>
        have hq := hx q (by simp)
        have hst : q + t.sum = rem := by simpa using hs
        refine ⟨q, hq.1, by omega, t, ?_, rfl⟩
        rw [mem_gen f (rem - q) q (by omega)]
        refine ⟨(List.pairwise_cons.mp hp).2, fun x hx' => ⟨(hx x (by simp [hx'])).1,
          (List.pairwise_cons.mp hp).1 x hx'⟩, by omega⟩

theorem nodup_loopL (g : Nat → Nat → List (List Nat)) (rem : Nat) (hg : ∀ r q, (g r q).Nodup) :
    ∀ p, (loopL g rem p).Nodup
  | 0 => by simp [loopL]
  | p + 1 => by
    rw [loopL]
    refine List.Nodup.append ((hg _ _).map (fun a b h => List.cons_injective h)) (nodup_loopL g rem hg p) ?_
    intro l h1 h2
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp h1
    obtain ⟨q, _, hq, t2, _, he⟩ := (mem_loopL g rem _ p).mp h2
    simp at he; omega

theorem nodup_gen : ∀ f rem maxp, (gen f rem maxp).Nodup
  | 0, rem, _ => by unfold gen; split <;> simp
  | f + 1, rem, maxp => by
    unfold gen; split
    · simp
    · exact nodup_loopL _ _ (fun r q => nodup_gen f r q) _

theorem foldLoop_eq {σ α : Type} (step : σ → Nat → σ) (leaf : σ → List Nat → α → α)
    (g : Nat → Nat → List (List Nat)) (go : Nat → Nat → σ → List Nat → α → α)
    (hgo : ∀ r q s ys acc, go r q s ys acc = (g r q).foldl (fun a l => leaf (l.foldl step s) (l.reverse ++ ys) a) acc)
    (rem : Nat) (s : σ) (ys : List Nat) :
    ∀ p acc, foldLoop step go rem s ys p acc =
      (loopL g rem p).foldl (fun a l => leaf (l.foldl step s) (l.reverse ++ ys) a) acc
  | 0, acc => by simp [foldLoop, loopL]
  | p + 1, acc => by
    rw [foldLoop, loopL, List.foldl_append, foldLoop_eq step leaf g go hgo rem s ys p, hgo, List.foldl_map]
    congr 1
    congr 1
    funext a l
    simp [List.foldl_cons]

/-- **The fold over the generator.** -/
theorem foldGen_eq {σ α : Type} (step : σ → Nat → σ) (leaf : σ → List Nat → α → α) :
    ∀ f rem maxp s ys acc, foldGen step leaf f rem maxp s ys acc =
      (gen f rem maxp).foldl (fun a l => leaf (l.foldl step s) (l.reverse ++ ys) a) acc
  | 0, rem, maxp, s, ys, acc => by unfold foldGen gen; split <;> simp
  | f + 1, rem, maxp, s, ys, acc => by
    unfold foldGen gen; split
    · simp
    · exact foldLoop_eq step leaf (gen f) (foldGen step leaf f)
        (fun r q s ys acc => foldGen_eq step leaf f r q s ys acc) rem s ys _ acc

end L15
