import Crank.K125.AutoKDefs
import CrankFast.AutoK4
/-! # K125, automata with 4 states: the reductions behind the checker `CrankFast.checkD4`

For any `(δ, a, f)` with four states the character sum of the statistic on `E_124` is reduced, without loss, to
one computed by the checker:
1. **unreachable states** (`statFrom_congr`): the statistic read from `0` only sees the states reachable from `0`,
   so their rows can be replaced by self-loops with weight 0;
2. **renaming the states** (`statFrom_perm`): a permutation fixing `0` brings the table to BFS normal form
   (`CrankFast.normal`, checked for the 65 536 tables in `perm_fact`);
3. **coboundaries** (`statFrom_cob`): the weights become zero on the tree edges (the shift is built from the unit
   tables, `tree_fact`);
4. **scaling** (`statFrom_smul`): multiplying `a` and `f` by a unit `k` multiplies the statistic by `k`, which
   permutes the residue classes; the first nonzero weight becomes 1.
`auto4_of_check` turns the checker's verdict on every code into the theorem; the nine `native_decide` parts are in
`AutoK4P0..8` and the theorem `auto4_cert` in `Auto4`. -/
namespace Crank.K125.AutoK4
open Crank Crank.K125 Crank.K125.AutoK Fin.CommRing

/-! ## The character (as in `Crank.K125.AutoK`, repeated so that this file does not load the 3-state parts) -/

/-- `ζ = 2^((P-1)/5)`, of order 5 in `Fin P`. -/
def zeta : Fin CrankFast.P := 2600993

theorem zeta_pow : zeta ^ 5 = 1 := by decide

theorem zeta_unit : IsUnit (zeta - 1) := isUnit_iff_exists_inv.mpr ⟨1161671063, by decide⟩

/-- The character `r ↦ ζ^r` of `ZMod 5`. -/
def chi (x : ZMod 5) : Fin CrankFast.P := zeta ^ x.val

theorem pow_mod5 (n : ℕ) : zeta ^ (n % 5) = zeta ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 5, pow_add, pow_mul, zeta_pow, one_pow, mul_one]

theorem chi_add (x y : ZMod 5) : chi (x + y) = chi x * chi y := by
  simp only [chi, ZMod.val_add, pow_mod5, pow_add]

theorem zt_eq (x : ZMod 5) : CrankFast.zt x = chi x := by fin_cases x <;> decide

theorem chi_statFrom {s : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (a : Fin (s + 1) → Fin 2 → ZMod 5)
    (f : Fin (s + 1) → ZMod 5) : ∀ (q : Fin (s + 1)) (w : List ℕ),
      chi (statFrom δ a f q w) = wt δ (fun q l => chi (a q l)) (fun q => chi (f q)) q w
  | q, [] => rfl
  | q, x :: w => by rw [statFrom, wt, chi_add, chi_statFrom δ a f _ w]

theorem ev_count (g : List ℕ → ZMod 5) : ∀ L : List (List ℕ),
    ev (fun r : Fin 5 => ((L.filter (fun w => (g w).val = r)).length : ℤ)) zeta = (L.map fun w => chi (g w)).sum
  | [] => by simp [ev]
  | x :: L => by
    rw [List.map_cons, List.sum_cons, ← ev_count g L]
    have hx : chi (g x) = ∑ r : Fin 5, (if (g x).val = r then 1 else 0 : Fin CrankFast.P) * zeta ^ (r : ℕ) := by
      rw [Finset.sum_eq_single (⟨(g x).val, ZMod.val_lt _⟩ : Fin 5)]
      · simp [chi]
      · intro b _ hb
        rw [ite_cond_eq_false _ _ (eq_false fun h => hb (Fin.ext h.symm)), zero_mul]
      · simp
    rw [hx, ev, ev, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : (g x).val = r <;> simp [List.filter_cons, h] <;> ring

/-! ## Generic lemmas on the statistic -/

section Generic
variable {s : ℕ}

/-- The statistic read from a state of a set closed under `δ` only depends on the rows of that set. -/
theorem statFrom_congr (δ δ' : Fin (s + 1) → Fin 2 → Fin (s + 1)) (a a' : Fin (s + 1) → Fin 2 → ZMod 5)
    (f f' : Fin (s + 1) → ZMod 5) (R : Fin (s + 1) → Bool) (hR : ∀ q l, R q = true → R (δ q l) = true)
    (hδ : ∀ q l, R q = true → δ' q l = δ q l) (ha : ∀ q l, R q = true → a' q l = a q l)
    (hf : ∀ q, R q = true → f' q = f q) :
    ∀ (q : Fin (s + 1)) (w : List ℕ), R q = true → statFrom δ' a' f' q w = statFrom δ a f q w
  | q, [], h => by simp [statFrom, hf q h]
  | q, x :: w, h => by
    rw [statFrom, statFrom, hδ q _ h, ha q _ h,
      statFrom_congr δ δ' a a' f f' R hR hδ ha hf (δ q (CrankFast.li x)) w (hR q _ h)]

/-- Renaming the states by `π` (with left inverse `ρ`) does not change the statistic. -/
theorem statFrom_perm (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (a : Fin (s + 1) → Fin 2 → ZMod 5)
    (f : Fin (s + 1) → ZMod 5) (π ρ : Fin (s + 1) → Fin (s + 1)) (hρπ : ∀ q, ρ (π q) = q) :
    ∀ (q : Fin (s + 1)) (w : List ℕ),
      statFrom (fun p l => π (δ (ρ p) l)) (fun p l => a (ρ p) l) (fun p => f (ρ p)) (π q) w = statFrom δ a f q w
  | q, [] => by simp [statFrom, hρπ]
  | q, x :: w => by
    simp only [statFrom, hρπ]
    rw [statFrom_perm δ a f π ρ hρπ (δ q (CrankFast.li x)) w]

/-- Scaling the weights scales the statistic. -/
theorem statFrom_smul (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (a : Fin (s + 1) → Fin 2 → ZMod 5)
    (f : Fin (s + 1) → ZMod 5) (k : ZMod 5) :
    ∀ (q : Fin (s + 1)) (w : List ℕ),
      statFrom δ (fun q l => k * a q l) (fun q => k * f q) q w = k * statFrom δ a f q w
  | q, [] => rfl
  | q, x :: w => by rw [statFrom, statFrom, statFrom_smul δ a f k _ w]; ring

end Generic

/-- Multiplying by a unit of `ZMod 5` permutes the residue classes. -/
theorem val_mul_iff (k x : ZMod 5) (r : Fin 5) (hk : k ≠ 0) :
    (k * x).val = r ↔ x.val = (k * k * k * (r.val : ZMod 5)).val := by
  revert k x r; decide

/-- Equidistribution is preserved by multiplying the statistic by a unit. -/
theorem equi_smul (L : List (List ℕ)) (g : List ℕ → ZMod 5) (k : ZMod 5) (hk : k ≠ 0)
    (h : Equi (fun r : Fin 5 => ((L.filter fun w => (g w).val = r).length : ℤ))) :
    Equi (fun r : Fin 5 => ((L.filter fun w => (k * g w).val = r).length : ℤ)) := by
  intro r r'
  have e : ∀ r : Fin 5, (L.filter fun w => (k * g w).val = r) =
      L.filter fun w => (g w).val = (⟨(k * k * k * (r.val : ZMod 5)).val, ZMod.val_lt _⟩ : Fin 5) := by
    intro r
    refine List.filter_congr fun w _ => ?_
    simp only [decide_eq_decide]
    rw [val_mul_iff k (g w) r hk]
  dsimp only
  rw [e r, e r']
  exact h _ _

/-! ## Codes of the tables -/

/-- The code of a transition table. -/
def dcode (δ : Fin 4 → Fin 2 → Fin 4) : ℕ :=
  (δ 0 0).val + 4 * (δ 0 1).val + 16 * (δ 1 0).val + 64 * (δ 1 1).val + 256 * (δ 2 0).val
    + 1024 * (δ 2 1).val + 4096 * (δ 3 0).val + 16384 * (δ 3 1).val

theorem dOf_dcode (δ : Fin 4 → Fin 2 → Fin 4) : CrankFast.dOf (dcode δ) = δ := by
  have h0 := (δ 0 0).isLt; have h1 := (δ 0 1).isLt; have h2 := (δ 1 0).isLt; have h3 := (δ 1 1).isLt
  have h4 := (δ 2 0).isLt; have h5 := (δ 2 1).isLt; have h6 := (δ 3 0).isLt; have h7 := (δ 3 1).isLt
  funext q l
  apply Fin.ext
  fin_cases q <;> fin_cases l <;> simp [CrankFast.dOf, dcode] <;> omega

theorem dcode_lt (δ : Fin 4 → Fin 2 → Fin 4) : dcode δ < 65536 := by
  have h0 := (δ 0 0).isLt; have h1 := (δ 0 1).isLt; have h2 := (δ 1 0).isLt; have h3 := (δ 1 1).isLt
  have h4 := (δ 2 0).isLt; have h5 := (δ 2 1).isLt; have h6 := (δ 3 0).isLt; have h7 := (δ 3 1).isLt
  simp only [dcode]; omega

/-! ## Facts on the 65 536 transition tables (`native_decide`) -/

/-- Reachability is closed under `δ` and contains `0`. -/
def reachOK (δ : Fin 4 → Fin 2 → Fin 4) : Bool :=
  CrankFast.reach δ 0 && CrankFast.F4.all fun q => CrankFast.F2.all fun l =>
    !CrankFast.reach δ q || CrankFast.reach δ (δ q l)

/-- The table with the unreachable rows replaced by self-loops. -/
def trim (δ : Fin 4 → Fin 2 → Fin 4) : Fin 4 → Fin 2 → Fin 4 :=
  fun q l => if CrankFast.reach δ q then δ q l else q

/-- The six permutations of `{1, 2, 3}` (fixing `0`), with their inverses. -/
def perms : List ((Fin 4 → Fin 4) × (Fin 4 → Fin 4)) :=
  [(![0, 1, 2, 3], ![0, 1, 2, 3]), (![0, 1, 3, 2], ![0, 1, 3, 2]), (![0, 2, 1, 3], ![0, 2, 1, 3]),
   (![0, 2, 3, 1], ![0, 3, 1, 2]), (![0, 3, 1, 2], ![0, 2, 3, 1]), (![0, 3, 2, 1], ![0, 3, 2, 1])]

/-- The renamed table. -/
def conj (π ρ : Fin 4 → Fin 4) (δ : Fin 4 → Fin 2 → Fin 4) : Fin 4 → Fin 2 → Fin 4 := fun p l => π (δ (ρ p) l)

/-- Some permutation brings the trimmed table to BFS normal form, with matching reachable sets. -/
def permOK (δ : Fin 4 → Fin 2 → Fin 4) : Bool :=
  perms.any fun pr => CrankFast.normal (conj pr.1 pr.2 (trim δ)) &&
    CrankFast.F4.all fun p => CrankFast.reach (conj pr.1 pr.2 (trim δ)) p == CrankFast.reach δ (pr.2 p)

theorem perms_inv : ∀ pr ∈ perms, (∀ q, pr.2 (pr.1 q) = q) ∧ pr.1 0 = 0 := by
  intro pr hpr
  simp only [perms, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩

/-- The residues mod 5. -/
def F5Z : List (ZMod 5) := [0, 1, 2, 3, 4]

/-- The 125 shifts `h` with `h 0 = 0`. -/
def shifts : List (Fin 4 → ZMod 5) :=
  F5Z.flatMap fun x => F5Z.flatMap fun y => F5Z.map fun z => ![0, x, y, z]

/-- The unit weight table at slot `(q', l')`. -/
def unit (q' : Fin 4) (l' : Fin 2) : Fin 4 → Fin 2 → ZMod 5 := fun q l => if q = q' ∧ l = l' then 1 else 0

/-- Bit `2q + l` of the zero mask. -/
def zbit (δ : Fin 4 → Fin 2 → Fin 4) (q : Fin 4) (l : Fin 2) : Bool :=
  (CrankFast.zmask δ / 2 ^ (2 * q.val + l.val)) % 2 == 1

/-- The shift `h` makes the unit table `(q', l')` zero on the masked slots of the reachable rows. -/
def treeOK (δ : Fin 4 → Fin 2 → Fin 4) (q' : Fin 4) (l' : Fin 2) (h : Fin 4 → ZMod 5) : Bool :=
  CrankFast.F4.all fun q => CrankFast.F2.all fun l =>
    !(CrankFast.reach δ q && zbit δ q l) || decide (unit q' l' q l - (h (δ q l) - h q) = 0)

/-- The shift found by search for the unit table `(q', l')`. -/
def hb (δ : Fin 4 → Fin 2 → Fin 4) (q' : Fin 4) (l' : Fin 2) : Fin 4 → ZMod 5 :=
  (shifts.find? fun h => treeOK δ q' l' h).getD 0

/-- In normal form: unreachable rows are self-loops and every unit table has its tree shift. -/
def normalOK (δ : Fin 4 → Fin 2 → Fin 4) : Bool :=
  !CrankFast.normal δ ||
    ((CrankFast.F4.all fun q => CrankFast.reach δ q || CrankFast.F2.all fun l => decide (δ q l = q)) &&
      (CrankFast.F4.all fun q => CrankFast.reach δ q || CrankFast.F2.all fun l => zbit δ q l) &&
      CrankFast.F4.all fun q' => CrankFast.F2.all fun l' => treeOK δ q' l' (hb δ q' l'))

def allFacts (c : ℕ) : Bool := let δ := CrankFast.dOf c; reachOK δ && permOK δ && normalOK δ

theorem mem_shifts (g : Fin 4 → ZMod 5) (hg : g ∈ shifts) : g 0 = 0 := by
  rw [shifts, List.mem_flatMap] at hg
  obtain ⟨x, -, hg⟩ := hg
  rw [List.mem_flatMap] at hg
  obtain ⟨y, -, hg⟩ := hg
  rw [List.mem_map] at hg
  obtain ⟨z, -, rfl⟩ := hg
  rfl

theorem hb_zero (δ : Fin 4 → Fin 2 → Fin 4) (q' : Fin 4) (l' : Fin 2) : hb δ q' l' 0 = 0 := by
  unfold hb
  cases e : shifts.find? (fun h => treeOK δ q' l' h) with
  | none => rfl
  | some g => exact mem_shifts g (List.mem_of_find?_eq_some e)

theorem facts : (List.range 65536).all allFacts = true := by native_decide

theorem facts_of (δ : Fin 4 → Fin 2 → Fin 4) : reachOK δ = true ∧ permOK δ = true ∧ normalOK δ = true := by
  have h := List.all_eq_true.mp facts (dcode δ) (List.mem_range.mpr (dcode_lt δ))
  simp only [allFacts, dOf_dcode, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## From the checker to the theorem -/

theorem mem_digs (m i : ℕ) (x : Fin 5) (h : (m / 2 ^ i) % 2 = 1 → x = 0) : x ∈ CrankFast.digs m i := by
  unfold CrankFast.digs
  split
  · rename_i hb
    rw [h (by simpa using hb)]; simp
  · simp [CrankFast.F5, List.mem_finRange]

theorem mk8_eta {α : Type} (g : Fin 4 → Fin 2 → α) :
    CrankFast.mk8 (g 0 0) (g 0 1) (g 1 0) (g 1 1) (g 2 0) (g 2 1) (g 3 0) (g 3 1) = g := by
  funext q l; fin_cases q <;> fin_cases l <;> rfl

theorem cube_mul_of_ne (x : Fin 5) (hx : x ≠ 0) : x * x * x * x = 1 := by revert x; decide

theorem cube_ne_zero (x : Fin 5) (hx : x ≠ 0) : x * x * x ≠ 0 := by revert x; decide

theorem firstOne_smul : ∀ l : List (Fin 5), ∃ k : Fin 5, k ≠ 0 ∧ CrankFast.firstOne (l.map (k * ·)) = true
  | [] => ⟨1, by decide, rfl⟩
  | x :: l => by
    by_cases hx : x = 0
    · obtain ⟨k, hk, h⟩ := firstOne_smul l
      refine ⟨k, hk, ?_⟩
      rw [List.map_cons, hx, show k * 0 = 0 by fin_cases k <;> rfl]
      exact h
    · refine ⟨x * x * x, cube_ne_zero x hx, ?_⟩
      rw [List.map_cons, cube_mul_of_ne x hx]
      rfl

theorem check_rep (δ : Fin 4 → Fin 2 → Fin 4) (hc : CrankFast.checkD4 124 (dcode δ) = true)
    (hn : CrankFast.normal δ = true) (r : Fin 4 → Fin 2 → ZMod 5) (hz : ∀ q l, zbit δ q l = true → r q l = 0)
    (h1 : CrankFast.firstOne [r 0 0, r 0 1, r 1 0, r 1 1, r 2 0, r 2 1, r 3 0, r 3 1] = true) :
    CrankFast.checkA4 124 δ r = true := by
  simp only [CrankFast.checkD4, dOf_dcode, hn, Bool.not_true, Bool.false_or, List.all_eq_true] at hc
  have hm : ∀ q l, (CrankFast.zmask δ / 2 ^ (2 * q.val + l.val)) % 2 = 1 → r q l = 0 := fun q l hb =>
    hz q l (by simp [zbit, hb])
  have := hc (r 0 0) (mem_digs _ 0 _ (hm 0 0)) (r 0 1) (mem_digs _ 1 _ (hm 0 1)) (r 1 0) (mem_digs _ 2 _ (hm 1 0))
    (r 1 1) (mem_digs _ 3 _ (hm 1 1)) (r 2 0) (mem_digs _ 4 _ (hm 2 0)) (r 2 1) (mem_digs _ 5 _ (hm 2 1))
    (r 3 0) (mem_digs _ 6 _ (hm 3 0)) (r 3 1) (mem_digs _ 7 _ (hm 3 1))
  rw [h1, mk8_eta (α := Fin 5) r] at this
  simpa using this

theorem ev4_eq : CrankFast.ev4 = bv (R := Fin CrankFast.P) := rfl

theorem ne_zero_of_checkA4 (δ : Fin 4 → Fin 2 → Fin 4) (r : Fin 4 → Fin 2 → ZMod 5)
    (h : CrankFast.checkA4 124 δ r = true) (f : Fin 4 → ZMod 5) :
    (Auto.E124.map fun w => chi (stat δ r f w)).sum ≠ 0 := by
  simp only [stat, chi_statFrom]
  have hl : ∀ w, wt δ (fun q l => chi (r q l)) (fun q => chi (f q)) 0 w =
      ∑ j, chi (f j) * wt δ (fun q l => chi (r q l)) (bv j) 0 w := fun w => wt_lin _ _ _ 0 w
  simp only [hl, Fin.sum_univ_four]
  rw [List.sum_map_add, List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
    List.sum_map_mul_left, List.sum_map_mul_left, Auto.E124, ← total_eq, ← total_eq, ← total_eq, ← total_eq]
  simp only [CrankFast.checkA4, List.all_eq_true, CrankFast.F5, List.mem_finRange, forall_const,
    bne_iff_ne, ne_eq, ev4_eq] at h
  have := h (f 0) (f 1) (f 2) (f 3)
  simpa only [zt_eq] using this

/-- **The reduction**, for a reading `rd` of the words (the identity, or the reversal): if the character sum is
nonzero for every normal table, every canonical weight table and every `f`, no additive automaton with at most
4 states is equidistributed mod 5 on `E_124`. -/
theorem auto4_gen (rd : List ℕ → List ℕ)
    (hrep : ∀ δ : Fin 4 → Fin 2 → Fin 4, CrankFast.normal δ = true → ∀ r : Fin 4 → Fin 2 → ZMod 5,
      (∀ q l, zbit δ q l = true → r q l = 0) →
      CrankFast.firstOne [r 0 0, r 0 1, r 1 0, r 1 1, r 2 0, r 2 1, r 3 0, r 3 1] = true →
      ∀ f, (Auto.E124.map fun w => chi (stat δ r f (rd w))).sum ≠ 0)
    (δ : Fin 4 → Fin 2 → Fin 4) (a : Fin 4 → Fin 2 → ZMod 5) (f : Fin 4 → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f (rd w)).val = r)).length : ℤ)) := by
  obtain ⟨hreach, hperm, -⟩ := facts_of δ
  simp only [reachOK, Bool.and_eq_true, List.all_eq_true, CrankFast.F4, CrankFast.F2, List.mem_finRange,
    forall_const, Bool.or_eq_true, Bool.not_eq_true'] at hreach
  obtain ⟨hR0, hRc⟩ := hreach
  have hR : ∀ q l, CrankFast.reach δ q = true → CrankFast.reach δ (δ q l) = true := by
    intro q l hq
    rcases hRc q l with h | h
    · rw [hq] at h; exact absurd h (by decide)
    · exact h
  -- 1. unreachable rows
  set a1 : Fin 4 → Fin 2 → ZMod 5 := fun q l => if CrankFast.reach δ q then a q l else 0 with ha1
  have e1 : ∀ w, stat δ a f w = stat (trim δ) a1 f w := fun w =>
    (statFrom_congr δ (trim δ) a a1 f f (CrankFast.reach δ) hR (fun q l hq => by simp [trim, hq])
      (fun q l hq => by simp [ha1, hq]) (fun _ _ => rfl) 0 w hR0).symm
  -- 2. renaming
  simp only [permOK, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, CrankFast.F4, List.mem_finRange,
    forall_const, beq_iff_eq] at hperm
  obtain ⟨pr, hpr, hn, hre⟩ := hperm
  obtain ⟨hρπ, hπ0⟩ := perms_inv pr hpr
  set δ2 := conj pr.1 pr.2 (trim δ) with hδ2
  set a2 : Fin 4 → Fin 2 → ZMod 5 := fun p l => a1 (pr.2 p) l with ha2
  set f2 : Fin 4 → ZMod 5 := fun p => f (pr.2 p) with hf2
  have e2 : ∀ w, stat (trim δ) a1 f w = stat δ2 a2 f2 w := by
    intro w
    have := statFrom_perm (trim δ) a1 f pr.1 pr.2 hρπ 0 w
    rw [hπ0] at this
    exact this.symm
  -- 3. coboundaries
  obtain ⟨-, -, hnorm⟩ := facts_of δ2
  simp only [normalOK, hn, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, CrankFast.F4,
    CrankFast.F2, List.mem_finRange, forall_const, Bool.or_eq_true, decide_eq_true_eq] at hnorm
  obtain ⟨⟨hloop, -⟩, htree⟩ := hnorm
  set h : Fin 4 → ZMod 5 := fun p => ∑ q', ∑ l', a2 q' l' * hb δ2 q' l' p with hh
  set r : Fin 4 → Fin 2 → ZMod 5 := fun q l => a2 q l - (h (δ2 q l) - h q) with hr
  have har : ∀ q l, a2 q l = r q l + (h (δ2 q l) - h q) := by intro q l; simp only [hr]; ring
  have hh0 : h 0 = 0 := by
    simp only [hh]
    exact Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun l' _ => by rw [hb_zero, mul_zero]
  have hz : ∀ q l, zbit δ2 q l = true → r q l = 0 := by
    intro q l hbq
    by_cases hq : CrankFast.reach δ2 q = true
    · have key : ∀ q' l', unit q' l' q l - (hb δ2 q' l' (δ2 q l) - hb δ2 q' l' q) = 0 := by
        intro q' l'
        have := htree q' l'
        simp only [treeOK, List.all_eq_true, CrankFast.F4, CrankFast.F2, List.mem_finRange, forall_const,
          Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
        rcases this q l with h' | h'
        · simp [hq, hbq] at h'
        · exact h'
      have hu : a2 q l = ∑ q', ∑ l', a2 q' l' * unit q' l' q l := by
        fin_cases q <;> fin_cases l <;> simp [unit, Fin.sum_univ_two]
      have : r q l = ∑ q', ∑ l', a2 q' l' * (unit q' l' q l - (hb δ2 q' l' (δ2 q l) - hb δ2 q' l' q)) := by
        simp only [hr, hh, mul_sub, Finset.sum_sub_distrib]
        rw [← hu]
      rw [this]
      exact Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun l' _ => by rw [key q' l', mul_zero]
    · rcases hloop q with h' | h'
      · exact absurd h' hq
      · have hl : δ2 q l = q := h' l
        have hq' : CrankFast.reach δ (pr.2 q) = false := by rw [← hre q]; simpa using hq
        simp [hr, hl, ha2, ha1, hq']
  -- 4. scaling
  obtain ⟨k0, hk0, h1⟩ := firstOne_smul [r 0 0, r 0 1, r 1 0, r 1 1, r 2 0, r 2 1, r 3 0, r 3 1]
  set k : ZMod 5 := k0 with hk_def
  have hk : k ≠ 0 := hk0
  have hne := hrep δ2 hn (fun q l => k * r q l) (fun q l hbq => by rw [hz q l hbq, mul_zero]) h1
    (fun q => k * (f2 + h) q)
  have e3 : ∀ w, stat δ a f w = statFrom δ2 r (f2 + h) 0 w := by
    intro w
    rw [e1, e2, stat, statFrom_cob δ2 a2 r f2 h har 0 w, hh0, sub_zero]
  intro H
  have H' : Equi (fun t : Fin 5 =>
      ((Auto.E124.filter (fun w => (statFrom δ2 r (f2 + h) 0 (rd w)).val = t)).length : ℤ)) := by
    simpa only [e3] using H
  have H2 := equi_smul Auto.E124 (fun w => statFrom δ2 r (f2 + h) 0 (rd w)) k hk H'
  have H3 := ev_eq_zero _ zeta zeta_pow zeta_unit H2
  rw [ev_count] at H3
  apply hne
  simpa only [stat, statFrom_smul] using H3


/-- **The reduction with the checker**: if `CrankFast.checkD4` passes on every code, no additive automaton with at
most 4 states is equidistributed mod 5 on `E_124`. -/
theorem auto4_of_check (hcheck : ∀ c < 65536, CrankFast.checkD4 124 c = true)
    (δ : Fin 4 → Fin 2 → Fin 4) (a : Fin 4 → Fin 2 → ZMod 5) (f : Fin 4 → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f w).val = r)).length : ℤ)) :=
  auto4_gen id (fun δ hn r hz h1 f => ne_zero_of_checkA4 δ r (check_rep δ (hcheck _ (dcode_lt δ)) hn r hz h1) f)
    δ a f

end Crank.K125.AutoK4
