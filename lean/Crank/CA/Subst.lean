import Crank.CA.Defs
import Crank.Decomp
/-!
Le sostituzioni dei pezzi: una parola scritta come `a₁ x₁ a₂ x₂ ⋯ a_r x_r tl` (i pezzi sono gli `xᵢ`) ha come cella
tutte le parole con gli `xᵢ` rifatti con parole della stessa somma. Tagli fuori dai pezzi invariati, cella uguale
per ogni membro, membri distinti.
-/
namespace Crank.CA
open Crank

/-- Le parole della cella, senza chiavi. -/
def substW (off : ℕ) (w : List ℕ) : List (ℕ × ℕ) → List (List ℕ)
  | [] => [w]
  | (c, s) :: ps =>
    let a := takeSum (c - off) w
    let b := takeSum s a.2
    (wordsOf s).flatMap fun f => (substW (c + s) b.2 ps).map fun v => a.1 ++ f ++ v

theorem subst_snd : ∀ (off : ℕ) (w : List ℕ) (ps : List (ℕ × ℕ)),
    (subst off w ps).map Prod.snd = substW off w ps
  | off, w, [] => rfl
  | off, w, (c, s) :: ps => by
    have ih := subst_snd (c + s) (takeSum s (takeSum (c - off) w).2).2 ps
    simp only [subst, substW, List.map_flatMap, List.map_map]
    conv_rhs => rw [← List.zipIdx_map_fst 0 (wordsOf s)]
    rw [List.flatMap_map]
    congr 1; funext fi
    rw [← ih, List.map_map]; rfl

/-- `a₁ x₁ a₂ x₂ ⋯ tl`. -/
def asm : List (List ℕ) → List (List ℕ) → List ℕ → List ℕ
  | a :: gs, x :: xs, tl => a ++ x ++ asm gs xs tl
  | _, _, tl => tl

/-- I pezzi di `asm gs xs tl` (somme `ss`), a partire dal taglio `off`. -/
def posOf (off : ℕ) : List (List ℕ) → List ℕ → List (ℕ × ℕ)
  | a :: gs, s :: ss => (off + a.sum, s) :: posOf (off + a.sum + s) gs ss
  | _, _ => []

/-- Tutte le tuple di parole con le somme date. -/
def tuples : List ℕ → List (List (List ℕ))
  | [] => [[]]
  | s :: ss => (wordsOf s).flatMap fun f => (tuples ss).map (f :: ·)

def Ws (xs : List (List ℕ)) : Prop := ∀ x ∈ xs, IsWord x

theorem mem_tuples : ∀ (ss : List ℕ) (fs : List (List ℕ)),
    fs ∈ tuples ss ↔ Ws fs ∧ fs.map List.sum = ss
  | [], fs => by
    simp only [tuples, List.mem_singleton, Ws, List.map_eq_nil_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨_, h⟩; exact h
  | s :: ss, fs => by
    simp only [tuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨f, hf, fs', hfs', rfl⟩
      obtain ⟨h1, h2⟩ := (mem_tuples ss fs').mp hfs'
      obtain ⟨h3, h4⟩ := (mem_wordsOf s f).mp hf
      refine ⟨?_, by simp [h2, h4]⟩
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [h3, h1 x hx]
    · rintro ⟨h1, h2⟩
      rcases fs with _ | ⟨f, fs'⟩
      · simp at h2
      · simp only [List.map_cons, List.cons.injEq] at h2
        refine ⟨f, (mem_wordsOf s f).mpr ⟨h1 f (by simp), h2.1⟩, fs',
          (mem_tuples ss fs').mpr ⟨fun x hx => h1 x (by simp [hx]), h2.2⟩, rfl⟩

theorem asm_word : ∀ (gs xs : List (List ℕ)) (tl : List ℕ), Ws gs → Ws xs → IsWord tl → IsWord (asm gs xs tl)
  | a :: gs, x :: xs, tl, h1, h2, h3 => by
    simp only [asm]
    exact isWord_append.mpr ⟨isWord_append.mpr ⟨h1 a (by simp), h2 x (by simp)⟩,
      asm_word gs xs tl (fun y hy => h1 y (by simp [hy])) (fun y hy => h2 y (by simp [hy])) h3⟩
  | [], _, _, _, _, h3 => by simpa [asm] using h3
  | _ :: _, [], _, _, _, h3 => by simpa [asm] using h3

theorem asm_sum : ∀ (gs xs ys : List (List ℕ)) (tl : List ℕ), xs.map List.sum = ys.map List.sum →
    (asm gs xs tl).sum = (asm gs ys tl).sum
  | a :: gs, x :: xs, y :: ys, tl, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [asm, List.sum_append, h.1, asm_sum gs xs ys tl h.2]
  | [], _, _, _, _ => by simp [asm]
  | _ :: _, [], [], _, _ => by simp [asm]
  | _ :: _, [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

theorem substW_asm : ∀ (off : ℕ) (gs xs : List (List ℕ)) (tl : List ℕ), Ws gs → Ws xs →
    gs.length = xs.length →
    substW off (asm gs xs tl) (posOf off gs (xs.map List.sum)) =
      (tuples (xs.map List.sum)).map (fun fs => asm gs fs tl)
  | off, [], [], tl, _, _, _ => by simp [asm, posOf, substW, tuples]
  | off, a :: gs, x :: xs, tl, h1, h2, hl => by
    have ha := h1 a (by simp)
    have hx := h2 x (by simp)
    have ih := substW_asm (off + a.sum + x.sum) gs xs tl (fun y hy => h1 y (by simp [hy]))
      (fun y hy => h2 y (by simp [hy])) (by simpa using hl)
    simp only [asm, List.map_cons, posOf, substW, tuples, Nat.add_sub_cancel_left]
    have e1 : takeSum a.sum (a ++ x ++ asm gs xs tl) = (a, x ++ asm gs xs tl) := by
      rw [List.append_assoc]; exact takeSum_exact a _ (isWord_pos ha)
    have e2 : takeSum x.sum (x ++ asm gs xs tl) = (x, asm gs xs tl) := takeSum_exact x _ (isWord_pos hx)
    rw [e1]; simp only; rw [e2]; simp only
    rw [ih, List.map_flatMap]
    congr 1; funext f
    rw [List.map_map, List.map_map]; rfl
  | _, [], _ :: _, _, _, _, hl => by simp at hl
  | _, _ :: _, [], _, _, _, hl => by simp at hl

theorem cancel_pre (f f' r r' : List ℕ) (hf : IsWord f) (hf' : IsWord f') (hs : f.sum = f'.sum)
    (h : f ++ r = f' ++ r') : f = f' ∧ r = r' := by
  have e1 := takeSum_exact f r (isWord_pos hf)
  have e2 := takeSum_exact f' r' (isWord_pos hf')
  rw [h] at e1
  rw [← hs, e1] at e2
  simp only [Prod.mk.injEq] at e2
  exact e2

theorem asm_inj : ∀ (gs fs fs' : List (List ℕ)) (tl : List ℕ), Ws fs → Ws fs' →
    fs.map List.sum = fs'.map List.sum → gs.length = fs.length →
    asm gs fs tl = asm gs fs' tl → fs = fs'
  | [], [], [], _, _, _, _, _, _ => rfl
  | a :: gs, f :: fs, f' :: fs', tl, h1, h2, hs, hl, h => by
    simp only [List.map_cons, List.cons.injEq] at hs
    simp only [asm, List.append_assoc] at h
    have h' := List.append_cancel_left h
    obtain ⟨rfl, hr⟩ := cancel_pre f f' _ _ (h1 f (by simp)) (h2 f' (by simp)) hs.1 h'
    rw [asm_inj gs fs fs' tl (fun y hy => h1 y (by simp [hy])) (fun y hy => h2 y (by simp [hy])) hs.2
      (by simpa using hl) hr]
  | [], _ :: _, _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, hl, _ => by simp at hl
  | _, [], _ :: _, _, _, _, hs, _, _ => by simp at hs
  | _, _ :: _, [], _, _, _, hs, _, _ => by simp at hs

theorem tuples_nodup : ∀ ss : List ℕ, (tuples ss).Nodup
  | [] => by simp [tuples]
  | s :: ss => by
    simp only [tuples]
    rw [List.nodup_flatMap]
    refine ⟨fun f _ => (tuples_nodup ss).map (fun a b h => by simpa using h), ?_⟩
    refine (wordsOf_nodup s).imp ?_
    intro f g hfg
    rw [Function.onFun, List.disjoint_left]
    intro y h1 h2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨_, _, e⟩ := List.mem_map.mp h2
    simp only [List.cons.injEq] at e
    exact hfg e.1.symm

theorem asm_nodup (gs : List (List ℕ)) (ss : List ℕ) (tl : List ℕ) (hl : gs.length = ss.length) :
    ((tuples ss).map (fun fs => asm gs fs tl)).Nodup := by
  apply (tuples_nodup ss).map_on
  intro fs hfs fs' hfs' h
  obtain ⟨a1, a2⟩ := (mem_tuples ss fs).mp hfs
  obtain ⟨b1, b2⟩ := (mem_tuples ss fs').mp hfs'
  have hlen : gs.length = fs.length := by rw [hl, ← a2, List.length_map]
  exact asm_inj gs fs fs' tl a1 b1 (by rw [a2, b2]) hlen h

/-- Fuori dai pezzi i tagli non cambiano. -/
theorem isCut_asm : ∀ (off : ℕ) (gs fs xs : List (List ℕ)) (tl : List ℕ) (p : ℕ),
    fs.map List.sum = xs.map List.sum → Ws gs → Ws fs → Ws xs →
    (∀ cs ∈ posOf off gs (xs.map List.sum), p + off ≤ cs.1 ∨ cs.1 + cs.2 ≤ p + off) →
    (isCut p (asm gs fs tl) ↔ isCut p (asm gs xs tl))
  | off, a :: gs, f :: fs, x :: xs, tl, p, hs, h1, h2, h3, hp => by
    simp only [List.map_cons, List.cons.injEq] at hs
    simp only [asm, List.append_assoc]
    have hp0 := hp (off + a.sum, x.sum) (by simp [posOf])
    simp only at hp0
    rcases hp0 with hp0 | hp0
    · rw [isCut_pre _ _ _ (by omega), isCut_pre _ _ _ (by omega)]
    · rw [← List.append_assoc, ← List.append_assoc, isCut_suf _ _ _ (by simp [hs.1]; omega),
        isCut_suf _ _ _ (by simp; omega)]
      simp only [List.sum_append, hs.1]
      apply isCut_asm (off + a.sum + x.sum) gs fs xs tl _ hs.2 (fun y hy => h1 y (by simp [hy]))
        (fun y hy => h2 y (by simp [hy])) (fun y hy => h3 y (by simp [hy]))
      intro cs hcs
      have := hp cs (by simp only [List.map_cons, posOf]; exact List.mem_cons_of_mem _ hcs)
      omega
  | _, [], _, _, _, _, _, _, _, _, _ => by simp [asm]
  | _, _ :: _, [], [], _, _, _, _, _, _, _ => by simp [asm]
  | _, _ :: _, [], _ :: _, _, _, hs, _, _, _, _ => by simp at hs
  | _, _ :: _, _ :: _, [], _, _, hs, _, _, _, _ => by simp at hs

end Crank.CA
