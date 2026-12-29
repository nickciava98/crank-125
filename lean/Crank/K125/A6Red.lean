import Crank.K125.A6OrdR
import Crank.K125.AutoK4Defs
import CrankSix.A6Run
/-! # K125, automata with 6 states: the reductions behind `CrankFast.A6Run.checkCode6`

As for 4 states (`AutoK4Defs`): unreachable rows, BFS renaming (facts checked on every code, `facts6`),
coboundaries along the BFS tree (the potential `pot`, proved here for every normal table), a translation by the
letter vector that makes the weight zero at the pivot (it shifts the statistic by `t · 124`), and scaling. -/
namespace Crank.K125.A6Red
open Crank Crank.K125 CrankFast CrankFast.A6Norm Crank.K125.AutoK

/-! ## Codes and vectors -/

theorem slotQ_two (q : Fin 6) (l : Fin 2) : slotQ (s := 5) (2 * q.val + l.val) = q := by
  apply Fin.ext; simp only [slotQ]; have := q.2; have := l.2; omega

theorem slotL_two (q : Fin 6) (l : Fin 2) : slotL (2 * q.val + l.val) = l := by
  apply Fin.ext; simp only [slotL]; have := l.2; omega

theorem ofVec_toVec (δ : Fin 6 → Fin 2 → Fin 6) : ofVec (toVec δ) = δ := by
  funext q l
  simp only [ofVec, toVec, Vector.getElem_ofFn, slotQ_two, slotL_two]

/-- The code of a transition table with 6 states. -/
def dcode6 (δ : Fin 6 → Fin 2 → Fin 6) : ℕ :=
  (δ 0 0).val + 6 * (δ 0 1).val + 36 * (δ 1 0).val + 216 * (δ 1 1).val + 1296 * (δ 2 0).val
    + 7776 * (δ 2 1).val + 46656 * (δ 3 0).val + 279936 * (δ 3 1).val + 1679616 * (δ 4 0).val
    + 10077696 * (δ 4 1).val + 60466176 * (δ 5 0).val + 362797056 * (δ 5 1).val

theorem dOf6_dcode6 (δ : Fin 6 → Fin 2 → Fin 6) : dOf6 (dcode6 δ) = δ := by
  have h0 := (δ 0 0).isLt; have h1 := (δ 0 1).isLt; have h2 := (δ 1 0).isLt; have h3 := (δ 1 1).isLt
  have h4 := (δ 2 0).isLt; have h5 := (δ 2 1).isLt; have h6 := (δ 3 0).isLt; have h7 := (δ 3 1).isLt
  have h8 := (δ 4 0).isLt; have h9 := (δ 4 1).isLt; have h10 := (δ 5 0).isLt; have h11 := (δ 5 1).isLt
  funext q l
  apply Fin.ext
  fin_cases q <;> fin_cases l <;> simp [dOf6, dcode6] <;> omega

theorem dcode6_lt (δ : Fin 6 → Fin 2 → Fin 6) : dcode6 δ < 6 ^ 12 := by
  have h0 := (δ 0 0).isLt; have h1 := (δ 0 1).isLt; have h2 := (δ 1 0).isLt; have h3 := (δ 1 1).isLt
  have h4 := (δ 2 0).isLt; have h5 := (δ 2 1).isLt; have h6 := (δ 3 0).isLt; have h7 := (δ 3 1).isLt
  have h8 := (δ 4 0).isLt; have h9 := (δ 4 1).isLt; have h10 := (δ 5 0).isLt; have h11 := (δ 5 1).isLt
  simp only [dcode6]; norm_num; omega

/-! ## `findFrom` and the BFS tree of a normal table -/

theorem findFrom_spec (P : ℕ → Bool) : ∀ (fuel i0 : ℕ), findFrom P i0 fuel < i0 + fuel → P (findFrom P i0 fuel) = true
  | 0, i0, h => by simp [findFrom] at h
  | fuel + 1, i0, h => by
    simp only [findFrom] at h ⊢
    split_ifs with hp
    · exact hp
    · rw [if_neg hp] at h
      exact findFrom_spec P fuel (i0 + 1) (by omega)

/-- A residue of `Fin 5` read in `ZMod 5`, and back. -/
def zf (x : Fin 5) : ZMod 5 := x

def fz (x : ZMod 5) : Fin 5 := x

theorem zf_fz (x : ZMod 5) : zf (fz x) = x := rfl

theorem zf_add (x y : Fin 5) : zf (x + y) = zf x + zf y := by revert x y; decide

theorem zf_sub (x y : Fin 5) : zf (x - y) = zf x - zf y := by revert x y; decide

theorem zf_zero : zf 0 = 0 := rfl

section Tree
variable {s : ℕ}

theorem pot_zero (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (w : Fin (s + 1) → Fin 2 → Fin 5) : pot δ w 0 = 0 := by
  rw [pot]; simp

theorem slotQ_gen (q : Fin (s + 1)) (l : Fin 2) : slotQ (s := s) (2 * q.val + l.val) = q := by
  apply Fin.ext; simp only [slotQ]; have := q.2; have := l.2
  rw [show (2 * q.val + l.val) / 2 = q.val by omega]; exact Nat.mod_eq_of_lt q.2

theorem slotL_gen (q : Fin (s + 1)) (l : Fin 2) : slotL (2 * q.val + l.val) = l := by
  apply Fin.ext; simp only [slotL]; have := l.2; omega

/-- The condition of `condK` on a state `1 ≤ p < k`. -/
theorem condK_tree {δ : Fin (s + 1) → Fin 2 → Fin (s + 1)} {k : ℕ} (h : condK δ k = true) {p : ℕ} (hp1 : 1 ≤ p)
    (hpk : p < k) (hps : p < s + 1) : fiN δ p < 2 * (s + 1) ∧ fiN δ p / 2 < p := by
  simp only [condK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h.2 p hps with (h' | h') | h'
  · omega
  · omega
  · exact ⟨h'.1.1, h'.1.2⟩

theorem condK_row {δ : Fin (s + 1) → Fin 2 → Fin (s + 1)} {k : ℕ} (h : condK δ k = true) (q : Fin (s + 1))
    (l : Fin 2) : (q.val < k → (δ q l).val < k) ∧ (¬ q.val < k → δ q l = q) := by
  simp only [condK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at h
  have := h.1 q l
  constructor
  · intro hq; simpa [hq] using this
  · intro hq; simpa [hq] using this

/-- **Tree edges.** On a normal table, along a tree edge `(q, l)` the potential of any weight table grows by the
weight of the edge. -/
theorem pot_tree (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (hn : normalG δ = true) (q : Fin (s + 1)) (l : Fin 2)
    (ht : A6Norm.isTree δ q l = true) (w : Fin (s + 1) → Fin 2 → Fin 5) :
    pot δ w (δ q l).val = pot δ w q.val + w q l := by
  simp only [normalG, Bool.and_eq_true, decide_eq_true_eq] at hn
  simp only [A6Norm.isTree, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨p, hps, ⟨hp1, hpk⟩, hfi⟩ := ht
  obtain ⟨hlt, hdiv⟩ := condK_tree hn.2 hp1 hpk hps
  have hspec := findFrom_spec (fun i => tgt δ i == p) (2 * (s + 1)) 0 (by rw [fiN] at hlt; omega)
  rw [← fiN] at hspec
  simp only [beq_iff_eq, tgt, hfi] at hspec
  have hlt2 : 2 * q.val + l.val < 2 * (s + 1) := by have := q.2; have := l.2; omega
  rw [if_pos hlt2, slotQ_gen, slotL_gen] at hspec
  rw [hspec, pot]
  have hc : 0 < p ∧ fiN δ p / 2 < p := ⟨by omega, hdiv⟩
  rw [dif_pos hc, hfi, slotQ_gen, slotL_gen, show (2 * q.val + l.val) / 2 = q.val by have := l.2; omega]

/-- `pot_tree` with residues. -/
theorem pot_treeZ (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (hn : normalG δ = true) (q : Fin (s + 1)) (l : Fin 2)
    (ht : A6Norm.isTree δ q l = true) (w : Fin (s + 1) → Fin 2 → Fin 5) :
    zf (pot δ w (δ q l).val) = zf (pot δ w q.val) + zf (w q l) := by
  rw [pot_tree δ hn q l ht w, zf_add]

theorem vpr_tree (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (hn : normalG δ = true) (q : Fin (s + 1)) (l : Fin 2)
    (ht : A6Norm.isTree δ q l = true) : vpr δ q l = 0 := by
  simp only [vpr]
  rw [pot_tree δ hn q l ht vv]
  generalize pot δ vv q.val = y
  generalize vv q l = x
  revert x y; decide

theorem findFrom_ge (P : ℕ → Bool) : ∀ (fuel i0 : ℕ), i0 ≤ findFrom P i0 fuel
  | 0, i0 => le_rfl
  | fuel + 1, i0 => by
    simp only [findFrom]
    split_ifs
    · exact le_rfl
    · exact le_trans (Nat.le_succ i0) (findFrom_ge P fuel (i0 + 1))

theorem one_le_kOf (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) : 1 ≤ kOf δ := findFrom_ge _ _ _

end Tree

/-! ## The facts of a table -/

section Facts
variable {s : ℕ}

theorem normVec_eq (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) : ofVec (normVec δ) = normT δ := by
  funext p l
  simp only [ofVec, normVec, Vector.getElem_ofFn, slotQ_gen, slotL_gen, normT, bfsP, bfsI, trimG, reachG]
  rfl

theorem facts_spec (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (h : facts δ = true) :
    reachG δ 0 = true ∧ (∀ q l, reachG δ q = true → reachG δ (δ q l) = true) ∧
    (∀ q, bfsI δ (bfsP δ q) = q) ∧ bfsP δ 0 = 0 ∧ normalG (normT δ) = true ∧
    (∀ q : Fin (s + 1), ¬ q.val < kOf (normT δ) → reachG δ (bfsI δ q) = false) := by
  simp only [facts, normVec_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, hc⟩, hinv⟩, hp0⟩, hk, hcond⟩, hrow⟩ := h
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at hc hinv hp0 hk hrow
  refine ⟨h0, fun q l hq => ?_, hinv, hp0, ?_, fun q hq => ?_⟩
  · rcases hc q l with h' | h'
    · exact absurd hq (by simp only [reachG, h']; decide)
    · exact h'
  · simp only [normalG, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hk, hcond⟩
  · rcases hrow q with h' | h'
    · exact absurd h' hq
    · exact h'

end Facts

/-! ## The canonical weight tables -/

theorem mem_prodL {α : Type} : ∀ (Ls : List (List α)) (L : List α),
    L ∈ prodL Ls ↔ List.Forall₂ (fun x l => x ∈ l) L Ls
  | [], L => by
    simp only [prodL, List.mem_singleton]
    constructor
    · rintro rfl; exact List.Forall₂.nil
    · intro h; cases h; rfl
  | M :: Ls, L => by
    simp only [prodL, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, L', hL', rfl⟩
      exact List.Forall₂.cons hx ((mem_prodL Ls L').mp hL')
    · intro h
      cases h with
      | cons hx hr => exact ⟨_, hx, _, (mem_prodL Ls _).mpr hr, rfl⟩

section Canon
variable {s : ℕ}

theorem ofList_entries (c : Fin (s + 1) → Fin 2 → Fin 5) : ofList (entries c) = c := by
  funext q l
  have hlt : 2 * q.val + l.val < 2 * (s + 1) := by have := q.2; have := l.2; omega
  simp only [ofList, entries, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
    Option.map_some, Option.getD_some, slotQ_gen, slotL_gen]

theorem mem_canon (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5)
    (hz : ∀ i < 2 * (s + 1), zeroSlot δ i = true → c (slotQ i) (slotL i) = 0)
    (hp : pivotG δ < 2 * (s + 1) → c (slotQ (pivotG δ)) (slotL (pivotG δ)) = 0)
    (h1 : firstOne (entries c) = true) : c ∈ canonListG δ := by
  rw [canonListG, List.mem_map]
  refine ⟨entries c, List.mem_filter.mpr ⟨(mem_prodL _ _).mpr ?_, h1⟩, ofList_entries c⟩
  rw [entries, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro i hi
  rw [List.mem_range] at hi
  simp only [allowed]
  split_ifs with h
  · rw [List.mem_singleton]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact hz i hi h
    · rw [beq_iff_eq] at h; subst h; exact hp hi
  · exact List.mem_finRange _

theorem entries_smul (c : Fin (s + 1) → Fin 2 → Fin 5) (k : Fin 5) :
    entries (fun q l => k * c q l) = (entries c).map (k * ·) := by
  simp only [entries, List.map_map]; rfl

end Canon

/-! ## Translation by the letter vector, shifts -/

section Shift
variable {s : ℕ}

/-- The letter values as residues. -/
def vz (q : Fin (s + 1)) (l : Fin 2) : ZMod 5 := vv q l

theorem vz_li (q : Fin (s + 1)) (x : ℕ) (hx : x = 1 ∨ x = 2) : vz q (li x) = (x : ZMod 5) := by
  rcases hx with rfl | rfl <;> rfl

theorem statFrom_vv (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (a : Fin (s + 1) → Fin 2 → ZMod 5)
    (f : Fin (s + 1) → ZMod 5) (t : ZMod 5) : ∀ (q : Fin (s + 1)) (w : List ℕ), IsWord w →
      statFrom δ (fun q l => a q l + t * vz q l) f q w = statFrom δ a f q w + t * (w.sum : ZMod 5)
  | q, [], _ => by simp [statFrom]
  | q, x :: w, hw => by
    obtain ⟨hx, hw'⟩ := isWord_cons.mp hw
    simp only [statFrom]
    rw [statFrom_vv δ a f t _ w hw', vz_li q x hx, List.sum_cons]
    push_cast; ring

theorem val_add_iff (x t : ZMod 5) (r : Fin 5) : (x + t).val = r ↔ x.val = ((r.val : ZMod 5) - t).val := by
  revert x t r; decide

/-- Equidistribution is preserved by adding a constant to the statistic. -/
theorem equi_add (L : List (List ℕ)) (g : List ℕ → ZMod 5) (t : ZMod 5)
    (h : Equi (fun r : Fin 5 => ((L.filter fun w => (g w).val = r).length : ℤ))) :
    Equi (fun r : Fin 5 => ((L.filter fun w => (g w + t).val = r).length : ℤ)) := by
  intro r r'
  have e : ∀ r : Fin 5, (L.filter fun w => (g w + t).val = r) =
      L.filter fun w => (g w).val = (⟨((r.val : ZMod 5) - t).val, ZMod.val_lt _⟩ : Fin 5) := by
    intro r
    refine List.filter_congr fun w _ => ?_
    simp only [decide_eq_decide]
    rw [val_add_iff (g w) t r]
  dsimp only
  rw [e r, e r']
  exact h _ _

end Shift

/-! ## The reduction -/

theorem equi_congr (L : List (List ℕ)) (g g' : List ℕ → ZMod 5) (hg : ∀ w ∈ L, g w = g' w)
    (h : Equi (fun r : Fin 5 => ((L.filter fun w => (g w).val = r).length : ℤ))) :
    Equi (fun r : Fin 5 => ((L.filter fun w => (g' w).val = r).length : ℤ)) := by
  intro r r'
  have e : ∀ r : Fin 5, (L.filter fun w => (g' w).val = r) = L.filter fun w => (g w).val = r := fun r =>
    List.filter_congr fun w hw => by rw [hg w hw]
  dsimp only
  rw [e r, e r']
  exact h _ _

/-- **The reduction**, for a reading `rd` of the words (the identity, or the reversal): if the facts hold for every
table and no canonical weight table of a normal table is equidistributed, no additive automaton with at most 6 states
is equidistributed mod 5 on `E_124`. -/
theorem auto6_gen (rd : List ℕ → List ℕ) (hrd : ∀ w ∈ Auto.E124, IsWord (rd w) ∧ (rd w).sum = 124)
    (hF : ∀ δ : Fin 6 → Fin 2 → Fin 6, facts δ = true)
    (hrep : ∀ δ2 : Fin 6 → Fin 2 → Fin 6, normalG δ2 = true → ∀ c ∈ canonListG δ2, ∀ f : Fin 6 → Fin 5,
      ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter fun w => (stat δ2 c f (rd w)).val = r).length : ℤ)))
    (δ : Fin 6 → Fin 2 → Fin 6) (a : Fin 6 → Fin 2 → ZMod 5) (f : Fin 6 → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter fun w => (stat δ a f (rd w)).val = r).length : ℤ)) := by
  obtain ⟨hR0, hRc, hinv, hP0, hn, hrow⟩ := facts_spec δ (hF δ)
  set δ2 := normT δ with hδ2
  set K := kOf δ2 with hK
  have hcond : condK δ2 K = true := by
    simp only [normalG, Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn.2
  -- 1. unreachable rows
  set a1 : Fin 6 → Fin 2 → ZMod 5 := fun q l => if reachG δ q then a q l else 0 with ha1
  have e1 : ∀ w, stat δ a f w = stat (trimG δ) a1 f w := fun w =>
    (AutoK4.statFrom_congr δ (trimG δ) a a1 f f (reachG δ) hRc (fun q l hq => by simp [trimG, hq])
      (fun q l hq => by simp [ha1, hq]) (fun _ _ => rfl) 0 w hR0).symm
  -- 2. renaming
  set a2 : Fin 6 → Fin 2 → ZMod 5 := fun p l => a1 (bfsI δ p) l with ha2
  set f2 : Fin 6 → ZMod 5 := fun p => f (bfsI δ p) with hf2
  have e2 : ∀ w, stat (trimG δ) a1 f w = stat δ2 a2 f2 w := by
    intro w
    have := AutoK4.statFrom_perm (trimG δ) a1 f (bfsP δ) (bfsI δ) hinv 0 w
    rw [hP0] at this
    exact this.symm
  -- 3. coboundaries along the tree
  set a2F : Fin 6 → Fin 2 → Fin 5 := fun q l => fz (a2 q l) with ha2F
  set h : Fin 6 → ZMod 5 := fun q => zf (pot δ2 a2F q.val) with hh
  set r : Fin 6 → Fin 2 → ZMod 5 := fun q l => a2 q l - (h (δ2 q l) - h q) with hr
  have har : ∀ q l, a2 q l = r q l + (h (δ2 q l) - h q) := by intro q l; simp only [hr]; ring
  have hh0 : h 0 = 0 := by simp only [hh, Fin.val_zero]; rw [pot_zero]; rfl
  have e3 : ∀ w, stat δ a f w = stat δ2 r (f2 + h) w := by
    intro w
    rw [e1, e2, stat, statFrom_cob δ2 a2 r f2 h har 0 w, hh0, sub_zero]; rfl
  have hrz : ∀ q l, (¬ q.val < K ∨ A6Norm.isTree δ2 q l = true) → r q l = 0 := by
    intro q l hql
    by_cases hq : q.val < K
    · have ht : A6Norm.isTree δ2 q l = true := hql.resolve_left (not_not.mpr hq)
      have := pot_treeZ δ2 hn q l ht a2F
      simp only [hr, hh]
      rw [this, ha2F, zf_fz]; ring
    · have hl : δ2 q l = q := (condK_row hcond q l).2 hq
      have hq' : reachG δ (bfsI δ q) = false := hrow q hq
      simp [hr, hl, ha2, ha1, hq']
  -- 4. translation: zero at the pivot
  set piv := pivotG δ2 with hpiv
  set vprz : Fin 6 → Fin 2 → ZMod 5 := fun q l => zf (vpr δ2 q l) with hvprz
  set potz : Fin 6 → ZMod 5 := fun q => zf (pot δ2 vv q.val) with hpotz
  set t : ZMod 5 := if piv < 12 then -(r (slotQ piv) (slotL piv)) *
    (vprz (slotQ piv) (slotL piv) * vprz (slotQ piv) (slotL piv) * vprz (slotQ piv) (slotL piv)) else 0 with ht
  set r' : Fin 6 → Fin 2 → ZMod 5 := fun q l => r q l + t * (if q.val < K then vprz q l else 0) with hr'
  set F : Fin 6 → ZMod 5 := (f2 + h) + fun q => t * potz q with hF'
  have hvz : ∀ q l, A6Norm.isTree δ2 q l = true → vprz q l = 0 := by
    intro q l htr
    simp only [hvprz]
    rw [vpr_tree δ2 hn q l htr]; rfl
  have e4 : ∀ u, IsWord u → u.sum = 124 → stat δ2 r (f2 + h) u = statFrom δ2 r' F 0 u - t * 124 := by
    intro u hu hs
    have hc1 : statFrom δ2 r' F 0 u = statFrom δ2 (fun q l => r q l + t * vprz q l) F 0 u :=
      AutoK4.statFrom_congr δ2 δ2 (fun q l => r q l + t * vprz q l) r' F F (fun q => decide (q.val < K))
        (fun q l hq => by simpa using (condK_row hcond q l).1 (by simpa using hq)) (fun _ _ _ => rfl)
        (fun q l hq => by simp only [hr']; rw [if_pos (by simpa using hq)]) (fun _ _ => rfl) 0 u
        (by simp only [decide_eq_true_eq]; exact one_le_kOf δ2)
    have hvv : ∀ q l, vz q l = vprz q l + (potz (δ2 q l) - potz q) := by
      intro q l
      simp only [hvprz, hpotz, vpr, zf_sub]
      show zf (vv q l) = _
      ring
    have hcob := statFrom_cob δ2 (fun q l => r q l + t * vz q l) (fun q l => r q l + t * vprz q l) (f2 + h)
      (fun q => t * potz q) (fun q l => by simp only [hvv]; ring) 0 u
    have hp0 : potz 0 = 0 := by simp only [hpotz, Fin.val_zero]; rw [pot_zero]; rfl
    rw [statFrom_vv δ2 r (f2 + h) t 0 u hu, hp0, mul_zero, sub_zero, hs] at hcob
    rw [← hF'] at hcob
    rw [hc1, stat, ← hcob]
    push_cast; ring
  have hr'z : ∀ i < 2 * 6, zeroSlot δ2 i = true → r' (slotQ i) (slotL i) = 0 := by
    intro i _ hz
    simp only [zeroSlot, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hz
    simp only [hr']
    rcases hz with hz | hz
    · rw [hrz _ _ (Or.inl hz), if_neg hz, mul_zero, add_zero]
    · rw [hrz _ _ (Or.inr hz)]
      split_ifs
      · rw [hvz _ _ hz, mul_zero, add_zero]
      · rw [mul_zero, add_zero]
  have hr'p : piv < 2 * 6 → r' (slotQ piv) (slotL piv) = 0 := by
    intro hp
    have hs := findFrom_spec (fun i => !zeroSlot δ2 i && vpr δ2 (slotQ i) (slotL i) != 0) (2 * 6) 0
      (by rw [hpiv, pivotG] at hp; omega)
    rw [← pivotG, ← hpiv] at hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hs
    obtain ⟨hz, hv⟩ := hs
    have hq : (slotQ (s := 5) piv).val < K := by
      by_contra hq
      simp [zeroSlot, ← hK, hq] at hz
    simp only [hr', if_pos hq, ht, if_pos (show piv < 12 by omega)]
    have h4 : vprz (slotQ piv) (slotL piv) * vprz (slotQ piv) (slotL piv) * vprz (slotQ piv) (slotL piv) *
        vprz (slotQ piv) (slotL piv) = 1 := AutoK4.cube_mul_of_ne _ hv
    have : r (slotQ piv) (slotL piv) + -r (slotQ piv) (slotL piv) * (vprz (slotQ piv) (slotL piv) *
        vprz (slotQ piv) (slotL piv) * vprz (slotQ piv) (slotL piv)) * vprz (slotQ piv) (slotL piv) =
        r (slotQ piv) (slotL piv) * (1 - vprz (slotQ piv) (slotL piv) * vprz (slotQ piv) (slotL piv) *
          vprz (slotQ piv) (slotL piv) * vprz (slotQ piv) (slotL piv)) := by ring
    rw [this, h4, sub_self, mul_zero]
  -- 5. scaling
  obtain ⟨k0, hk0, h1⟩ := AutoK4.firstOne_smul (entries (s := 5) (fun q l => fz (r' q l)))
  set k : ZMod 5 := k0 with hk_def
  have hk : k ≠ 0 := hk0
  set c : Fin 6 → Fin 2 → ZMod 5 := fun q l => k * r' q l with hc
  have hcm : (fun q l => fz (c q l)) ∈ canonListG δ2 := by
    refine mem_canon δ2 _ (fun i hi hz => ?_) (fun hp => ?_) ?_
    · show fz (k * r' _ _) = 0; rw [hr'z i hi hz, mul_zero]; rfl
    · show fz (k * r' _ _) = 0; rw [hr'p hp, mul_zero]; rfl
    · have : entries (s := 5) (fun q l => fz (c q l)) = (entries (s := 5) (fun q l => fz (r' q l))).map (k0 * ·) := by
        simp only [entries, List.map_map]; rfl
      rw [this]; exact h1
  have hne := hrep δ2 hn _ hcm (fun q => fz (k * F q))
  -- 6. the chain
  intro H
  have H1 : Equi (fun x : Fin 5 => ((Auto.E124.filter fun w =>
      (statFrom δ2 r' F 0 (rd w) + -(t * 124)).val = x).length : ℤ)) := by
    refine equi_congr _ _ _ (fun w hw => ?_) H
    rw [e3, e4 _ (hrd w hw).1 (hrd w hw).2, sub_eq_add_neg]
  have H2 := equi_add _ _ (t * 124) H1
  have H3 : Equi (fun x : Fin 5 => ((Auto.E124.filter fun w => (statFrom δ2 r' F 0 (rd w)).val = x).length : ℤ)) :=
    equi_congr _ _ _ (fun w _ => by ring) H2
  have H4 := AutoK4.equi_smul _ _ k hk H3
  apply hne
  refine equi_congr _ _ _ (fun w _ => ?_) H4
  exact (AutoK4.statFrom_smul δ2 r' F k 0 (rd w)).symm

/-! ## From the checker to the theorem -/

theorem factsRange6_spec : ∀ (len lo : ℕ), factsRange6 lo len = true → ∀ i < len, facts6 (lo + i) = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | len + 1, lo, h, i, hi => by
    simp only [factsRange6, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact h.1
    · rw [show lo + (i + 1) = (lo + 1) + i by omega]
      exact factsRange6_spec len (lo + 1) h.2 i (by omega)

theorem checkRange6_spec : ∀ (len lo : ℕ), A6Run.checkRange6 lo len = true → ∀ i < len, A6Run.checkCode6 (lo + i) = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | len + 1, lo, h, i, hi => by
    simp only [A6Run.checkRange6, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact h.1
    · rw [show lo + (i + 1) = (lo + 1) + i by omega]
      exact checkRange6_spec len (lo + 1) h.2 i (by omega)

theorem mem_E124 {w : List ℕ} (hw : w ∈ Auto.E124) : IsWord w ∧ w.sum = 124 := by
  rw [Auto.E124, List.mem_filter] at hw
  exact (mem_wordsOf 124 w).mp hw.1

/-- **Automata with at most 6 states.** If the facts and the checker pass on every code, no additive automaton with at
most 6 states, read from the left or from the right, is equidistributed mod 5 on `E_124`. -/
theorem auto6_of_check (hF : ∀ c < 6 ^ 12, facts6 c = true) (hC : ∀ c < 6 ^ 12, A6Run.checkCode6 c = true)
    (δ : Fin 6 → Fin 2 → Fin 6) (a : Fin 6 → Fin 2 → ZMod 5) (f : Fin 6 → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f w).val = r)).length : ℤ)) ∧
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f w.reverse).val = r)).length : ℤ)) := by
  have hF' : ∀ δ : Fin 6 → Fin 2 → Fin 6, facts δ = true := by
    intro δ
    have := hF _ (dcode6_lt δ)
    rwa [facts6, dOf6_dcode6, ofVec_toVec] at this
  have hB : ∀ δ2 : Fin 6 → Fin 2 → Fin 6, normalG δ2 = true → ∀ c ∈ canonListG δ2,
      checkBoth (s := 5) 124 δ2 c = true := by
    intro δ2 hn c hc
    have := hC _ (dcode6_lt δ2)
    simp only [A6Run.checkCode6, dOf6_dcode6, ofVec_toVec, normal6, hn, Bool.not_true, Bool.false_or,
      List.all_eq_true, canonList6] at this
    exact this c hc
  refine ⟨auto6_gen id (fun w hw => mem_E124 hw) hF' (fun δ2 hn c hc f => ?_) δ a f,
    auto6_gen List.reverse (fun w hw => ?_) hF' (fun δ2 hn c hc f => ?_) δ a f⟩
  · exact (A6OrdR.checkBoth_sound δ2 c (hB δ2 hn c hc) f).1
  · obtain ⟨h1, h2⟩ := mem_E124 hw
    exact ⟨fun x hx => h1 x (List.mem_reverse.mp hx), by rw [List.sum_reverse, h2]⟩
  · exact (A6OrdR.checkBoth_sound δ2 c (hB δ2 hn c hc) f).2

/-! ## Fewer states -/

theorem statFrom_embed {s t : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (a : Fin (s + 1) → Fin 2 → ZMod 5)
    (f : Fin (s + 1) → ZMod 5) (ι : Fin (s + 1) → Fin (t + 1)) (δ' : Fin (t + 1) → Fin 2 → Fin (t + 1))
    (a' : Fin (t + 1) → Fin 2 → ZMod 5) (f' : Fin (t + 1) → ZMod 5) (hδ : ∀ q l, δ' (ι q) l = ι (δ q l))
    (ha : ∀ q l, a' (ι q) l = a q l) (hf : ∀ q, f' (ι q) = f q) :
    ∀ (q : Fin (s + 1)) (w : List ℕ), statFrom δ' a' f' (ι q) w = statFrom δ a f q w
  | q, [] => hf q
  | q, x :: w => by
    rw [statFrom, statFrom, hδ, ha, statFrom_embed δ a f ι δ' a' f' hδ ha hf _ w]

/-- The table with `s + 1 ≤ 6` states inside 6 states (the other states are self-loops). -/
def emb6 {s : ℕ} (hs : s + 1 ≤ 6) (q : Fin (s + 1)) : Fin 6 := ⟨q.val, by omega⟩

def back6 {s : ℕ} (q : Fin 6) (h : q.val < s + 1) : Fin (s + 1) := ⟨q.val, h⟩

/-- **Automata with at most 6 states, any number of states.** -/
theorem auto_le6 (H6 : ∀ (δ : Fin 6 → Fin 2 → Fin 6) (a : Fin 6 → Fin 2 → ZMod 5) (f : Fin 6 → ZMod 5),
      ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f w).val = r)).length : ℤ)) ∧
      ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f w.reverse).val = r)).length : ℤ)))
    {s : ℕ} (hs : s + 1 ≤ 6) (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (a : Fin (s + 1) → Fin 2 → ZMod 5)
    (f : Fin (s + 1) → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f w).val = r)).length : ℤ)) ∧
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f w.reverse).val = r)).length : ℤ)) := by
  set δ' : Fin 6 → Fin 2 → Fin 6 := fun q l => if h : q.val < s + 1 then emb6 hs (δ (back6 q h) l) else q
  set a' : Fin 6 → Fin 2 → ZMod 5 := fun q l => if h : q.val < s + 1 then a (back6 q h) l else 0
  set f' : Fin 6 → ZMod 5 := fun q => if h : q.val < s + 1 then f (back6 q h) else 0
  have hb : ∀ q : Fin (s + 1), back6 (emb6 hs q) q.2 = q := fun q => rfl
  have he : ∀ w, stat δ' a' f' w = stat δ a f w := by
    intro w
    have hq : ∀ q : Fin (s + 1), (emb6 hs q).val < s + 1 := fun q => q.2
    exact statFrom_embed δ a f (emb6 hs) δ' a' f' (fun q l => by simp only [δ']; rw [dif_pos (hq q)]; rfl)
      (fun q l => by simp only [a']; rw [dif_pos (hq q)]; rfl) (fun q => by simp only [f']; rw [dif_pos (hq q)]; rfl) 0 w
  obtain ⟨h1, h2⟩ := H6 δ' a' f'
  simp only [he] at h1 h2
  exact ⟨h1, h2⟩

end Crank.K125.A6Red
