import Crank.Words
import Crank.K125.Eval
/-! # K125, automata: definitions, dynamic programme and its correctness

The certificate `auto_cert` is in `Crank.K125.Auto`.

An additive automaton over the alphabet `{1, 2}` has a transition table `δ : Fin 2 → Fin 2 → Fin 2`
(state, letter index: letter 1 ↦ 0, letter 2 ↦ 1), start state 0, transition weights
`a : Fin 2 → Fin 2 → ZMod 5` and final weights `f : Fin 2 → ZMod 5`; the statistic of a word is the
sum of the transition weights along the run plus the final weight of the last state.

For every `(δ, a, f)` the statistic is not equidistributed mod 5 on
`E_124 = {w ∈ W_124 : w not ordered}`: its character sum `∑_{w ∈ E_124} ζ^stat(w)` (with `ζ` of
order 5 in `ZMod P`) is nonzero. The sum is computed without enumeration: a dynamic programme over
the length for all words, and one over the largest tail for the ordered words. -/
namespace Crank.K125.Auto
open Crank Crank.K125

/-! ## The automaton and its statistic -/

/-- Letter index: `2 ↦ 1`, every other letter (i.e. `1`) `↦ 0`. -/
def li (x : ℕ) : Fin 2 := if x = 2 then 1 else 0

theorem li_one : li 1 = 0 := rfl
theorem li_two : li 2 = 1 := rfl

/-- The statistic read from state `q`. -/
def statFrom (δ : Fin 2 → Fin 2 → Fin 2) (a : Fin 2 → Fin 2 → ZMod 5) (f : Fin 2 → ZMod 5) :
    Fin 2 → List ℕ → ZMod 5
  | q, [] => f q
  | q, x :: w => a q (li x) + statFrom δ a f (δ q (li x)) w

/-- The statistic of the automaton `(δ, a, f)` with start state 0. -/
def stat (δ : Fin 2 → Fin 2 → Fin 2) (a : Fin 2 → Fin 2 → ZMod 5) (f : Fin 2 → ZMod 5)
    (w : List ℕ) : ZMod 5 :=
  statFrom δ a f 0 w

/-- The excluded words `E_124`. -/
def E124 : List (List ℕ) := (wordsOf 124).filter (fun w => !ordered w)

/-! ## Multiplicative weights in `ZMod P` -/

/-- A prime `≡ 1 (mod 5)`. -/
abbrev P : ℕ := 2147482501

abbrev R := ZMod P

/-- `ζ = 2^((P-1)/5)`, of order 5. -/
def zeta : R := 2600993

theorem zeta_pow : zeta ^ 5 = 1 := by decide

theorem zeta_unit : IsUnit (zeta - 1) := isUnit_iff_exists_inv.mpr ⟨1161671063, by decide⟩

/-- The character `r ↦ ζ^r` of `ZMod 5`. -/
def chi (x : ZMod 5) : R := zeta ^ x.val

theorem pow_mod5 (n : ℕ) : zeta ^ (n % 5) = zeta ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 5, pow_add, pow_mul, zeta_pow, one_pow, mul_one]

theorem chi_add (x y : ZMod 5) : chi (x + y) = chi x * chi y := by
  simp only [chi, ZMod.val_add, pow_mod5, pow_add]

/-- Weight of a word read from state `q`: product of `y` along the run, times `fv` of the last state. -/
def wt (δ : Fin 2 → Fin 2 → Fin 2) (y : Fin 2 → Fin 2 → R) (fv : Fin 2 → R) :
    Fin 2 → List ℕ → R
  | q, [] => fv q
  | q, x :: w => y q (li x) * wt δ y fv (δ q (li x)) w

/-- Product of `y` along the run of a word. -/
def prodW (δ : Fin 2 → Fin 2 → Fin 2) (y : Fin 2 → Fin 2 → R) : Fin 2 → List ℕ → R
  | _, [] => 1
  | q, x :: w => y q (li x) * prodW δ y (δ q (li x)) w

/-- The state reached after a word. -/
def runW (δ : Fin 2 → Fin 2 → Fin 2) : Fin 2 → List ℕ → Fin 2
  | q, [] => q
  | q, x :: w => runW δ (δ q (li x)) w

theorem wt_append (δ : Fin 2 → Fin 2 → Fin 2) (y : Fin 2 → Fin 2 → R) (fv : Fin 2 → R) :
    ∀ (q : Fin 2) (u v : List ℕ), wt δ y fv q (u ++ v) = prodW δ y q u * wt δ y fv (runW δ q u) v
  | q, [], v => by simp [prodW, runW]
  | q, x :: u, v => by
    simp only [List.cons_append, wt, prodW, runW, wt_append δ y fv _ u v, mul_assoc]

theorem chi_statFrom (δ : Fin 2 → Fin 2 → Fin 2) (a : Fin 2 → Fin 2 → ZMod 5) (f : Fin 2 → ZMod 5) :
    ∀ (q : Fin 2) (w : List ℕ),
      chi (statFrom δ a f q w) = wt δ (fun q l => chi (a q l)) (fun q => chi (f q)) q w
  | q, [] => rfl
  | q, x :: w => by rw [statFrom, wt, chi_add, chi_statFrom δ a f _ w]

/-- The two basis final vectors. -/
def ev0 : Fin 2 → R := fun q => if q = 0 then 1 else 0
def ev1 : Fin 2 → R := fun q => if q = 0 then 0 else 1

theorem wt_lin (δ : Fin 2 → Fin 2 → Fin 2) (y : Fin 2 → Fin 2 → R) (fv : Fin 2 → R) :
    ∀ (q : Fin 2) (w : List ℕ), wt δ y fv q w = fv 0 * wt δ y ev0 q w + fv 1 * wt δ y ev1 q w
  | q, [] => by fin_cases q <;> simp [wt, ev0, ev1]
  | q, x :: w => by rw [wt, wt, wt, wt_lin δ y fv _ w]; ring

/-! ## The dynamic programme -/

abbrev V := R × R

/-- Component `q` of a pair. -/
def pick (u : V) (q : Fin 2) : R := if q = 0 then u.1 else u.2

/-- The pair `(g 0, g 1)`. -/
def mkV (g : Fin 2 → R) : V := (g 0, g 1)

theorem pick_mkV (g : Fin 2 → R) (q : Fin 2) : pick (mkV g) q = g q := by
  fin_cases q <;> rfl

/-- Array built by pushing `F A` onto `A`, `k` times. -/
def build {α : Type} (F : Array α → α) : ℕ → Array α
  | 0 => #[]
  | k + 1 => let A := build F k; A.push (F A)

/-- All words: `swIter n = (S_n, S_{n+1})`, `S_n(q) = ∑_{w ∈ W_n} wt q w`. -/
def swIter (δ : Fin 2 → Fin 2 → Fin 2) (y : Fin 2 → Fin 2 → R) (fv : Fin 2 → R) : ℕ → V × V
  | 0 => (mkV fv, mkV fun q => y q 0 * fv (δ q 0))
  | n + 1 =>
    let s := swIter δ y fv n
    (s.2, (y 0 0 * pick s.2 (δ 0 0) + y 0 1 * pick s.1 (δ 0 1),
      y 1 0 * pick s.2 (δ 1 0) + y 1 1 * pick s.1 (δ 1 1)))

/-- The prefix `2 1^m`. -/
def pre (m : ℕ) : List ℕ := 2 :: List.replicate m 1

/-- Entry `n` of row `m` from row `m + 1` (`prev`) and the entries `< n` of row `m` (`A`). -/
def rowF (m : ℕ) (prev : Array V) (p : V) (e0 e1 : Fin 2) (A : Array V) : V :=
  let n := A.size
  let b := prev.getD n 0
  if m + 2 ≤ n then
    let u := A.getD (n - (m + 2)) 0
    (b.1 + p.1 * pick u e0, b.2 + p.2 * pick u e1)
  else b

/-- Row `m` (indices `0..N`) from row `m + 1`. -/
def rowStep (δ : Fin 2 → Fin 2 → Fin 2) (y : Fin 2 → Fin 2 → R) (N m : ℕ) (prev : Array V) :
    Array V :=
  build (rowF m prev (prodW δ y 0 (pre m), prodW δ y 1 (pre m)) (runW δ 0 (pre m))
    (runW δ 1 (pre m))) (N + 1)

/-- The row `m = N + 1`: only the empty word. -/
def rowTop (fv : Fin 2 → R) (N : ℕ) : Array V :=
  build (fun A => if A.size = 0 then mkV fv else 0) (N + 1)

/-- `rows k` is the row `m = N + 1 - k`. -/
def rows (δ : Fin 2 → Fin 2 → Fin 2) (y : Fin 2 → Fin 2 → R) (fv : Fin 2 → R) (N : ℕ) :
    ℕ → Array V
  | 0 => rowTop fv N
  | k + 1 => rowStep δ y N (N - k) (rows δ y fv N k)

/-- Ordered words: `osIter B n = O_n`, from the row `B` of `m = 0`. -/
def osIter (δ : Fin 2 → Fin 2 → Fin 2) (y : Fin 2 → Fin 2 → R) (B : Array V) : ℕ → V
  | 0 => B.getD 0 0
  | n + 1 =>
    let o := osIter δ y B n
    let b := B.getD (n + 1) 0
    (b.1 + y 0 0 * pick o (δ 0 0), b.2 + y 1 0 * pick o (δ 1 0))

/-- `∑_{w ∈ E_N} wt 0 w`. -/
def total (δ : Fin 2 → Fin 2 → Fin 2) (y : Fin 2 → Fin 2 → R) (fv : Fin 2 → R) (N : ℕ) : R :=
  pick (swIter δ y fv N).1 0 - pick (osIter δ y (rows δ y fv N (N + 1)) N) 0

/-! ## The checker -/

/-- A table `Fin 2 → Fin 2 → α` from its four entries. -/
def mkF {α : Type} (x00 x01 x10 x11 : α) : Fin 2 → Fin 2 → α :=
  fun q l => if q = 0 then (if l = 0 then x00 else x01) else (if l = 0 then x10 else x11)

theorem mkF_eta {α : Type} (g : Fin 2 → Fin 2 → α) : mkF (g 0 0) (g 0 1) (g 1 0) (g 1 1) = g := by
  funext q l; fin_cases q <;> fin_cases l <;> rfl

/-- The residues mod 5. -/
def F5 : List (ZMod 5) := List.finRange 5

theorem mem_F5 (x : ZMod 5) : x ∈ F5 := List.mem_finRange x

/-- Number of `(a, f)` with zero character sum, for one `δ` (sanity checks). -/
def zeros (δ : Fin 2 → Fin 2 → Fin 2) (N : ℕ) : ℕ :=
  F5.foldl (fun c a00 => F5.foldl (fun c a01 =>
  F5.foldl (fun c a10 => F5.foldl (fun c a11 =>
    let a := mkF a00 a01 a10 a11
    let y : Fin 2 → Fin 2 → R := fun q l => chi (a q l)
    let t0 := total δ y ev0 N
    let t1 := total δ y ev1 N
    F5.foldl (fun c f0 => F5.foldl (fun c f1 =>
      if chi f0 * t0 + chi f1 * t1 = 0 then c + 1 else c) c) c) c) c) c) 0

/-- The 16 transition tables, as quadruples `(δ 0 0, δ 0 1, δ 1 0, δ 1 1)`. -/
def deltas : List (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  (List.finRange 2).flatMap fun d00 => (List.finRange 2).flatMap fun d01 =>
  (List.finRange 2).flatMap fun d10 => (List.finRange 2).map fun d11 => (d00, d01, d10, d11)

theorem mem_deltas (d : Fin 2 × Fin 2 × Fin 2 × Fin 2) : d ∈ deltas := by
  revert d; decide

/-- For one `δ` and every `(a, f)` the character sum on `E_N` is nonzero. -/
def checkD (N : ℕ) (d : Fin 2 × Fin 2 × Fin 2 × Fin 2) : Bool :=
  let δ := mkF d.1 d.2.1 d.2.2.1 d.2.2.2
  F5.all fun a00 => F5.all fun a01 =>
  F5.all fun a10 => F5.all fun a11 =>
  let a := mkF a00 a01 a10 a11
  let y : Fin 2 → Fin 2 → R := fun q l => chi (a q l)
  let t0 := total δ y ev0 N
  let t1 := total δ y ev1 N
  F5.all fun f0 => F5.all fun f1 =>
    chi f0 * t0 + chi f1 * t1 != 0

/-- The check on a list of tables (split in three files, run in parallel). -/
def checkL (N : ℕ) (l : List (Fin 2 × Fin 2 × Fin 2 × Fin 2)) : Bool := l.all (checkD N)

theorem checkL_append (N : ℕ) (l₁ l₂ : List (Fin 2 × Fin 2 × Fin 2 × Fin 2)) :
    checkL N (l₁ ++ l₂) = (checkL N l₁ && checkL N l₂) := List.all_append

/-! ## Correctness of the programme for all words -/

section Proofs
variable (δ : Fin 2 → Fin 2 → Fin 2) (y : Fin 2 → Fin 2 → R) (fv : Fin 2 → R)

/-- `S_n(q) = ∑_{w ∈ W_n} wt q w`. -/
def SWs (q : Fin 2) (n : ℕ) : R := ((wordsOf n).map (wt δ y fv q)).sum

theorem SWs_zero (q : Fin 2) : SWs δ y fv q 0 = fv q := by simp [SWs, wordsOf, wt]

theorem SWs_one (q : Fin 2) : SWs δ y fv q 1 = y q 0 * fv (δ q 0) := by
  simp [SWs, wordsOf, wt, li_one]

theorem SWs_succ_succ (q : Fin 2) (n : ℕ) :
    SWs δ y fv q (n + 2) = y q 0 * SWs δ y fv (δ q 0) (n + 1) + y q 1 * SWs δ y fv (δ q 1) n := by
  simp [SWs, wordsOf, List.map_map, Function.comp_def, wt, li_one, li_two, List.sum_map_mul_left]

theorem swIter_spec : ∀ n, swIter δ y fv n =
    (mkV fun q => SWs δ y fv q n, mkV fun q => SWs δ y fv q (n + 1))
  | 0 => by simp only [swIter, SWs_zero, Nat.zero_add, SWs_one]
  | n + 1 => by
    rw [swIter, swIter_spec n]
    simp only [pick_mkV]
    simp only [mkV, SWs_succ_succ]

/-! ## Ordered words as sets of words -/

/-- `τ` is nondecreasing with all terms `≥ m`. -/
def nondecrFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | m, t :: τ => decide (m ≤ t) && nondecrFrom t τ

theorem nondecr_cons : ∀ (t : ℕ) (τ : List ℕ), nondecr (t :: τ) = nondecrFrom t τ
  | _, [] => rfl
  | t, b :: l => by rw [nondecr, nondecr_cons b l, nondecrFrom]

theorem ordered_eq (w : List ℕ) : ordered w = nondecrFrom 0 (code w).2 := by
  unfold ordered
  generalize (code w).2 = τ
  rcases τ with _ | ⟨t, τ⟩
  · rfl
  · rw [nondecr_cons, nondecrFrom]; simp

theorem nondecrFrom_mono {m : ℕ} {τ : List ℕ} (h : nondecrFrom (m + 1) τ = true) :
    nondecrFrom m τ = true := by
  rcases τ with _ | ⟨t, τ⟩
  · rfl
  · simp only [nondecrFrom, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, h.2⟩

theorem code_one (w : List ℕ) : code (1 :: w) = ((code w).1 + 1, (code w).2) := by simp [code]

theorem code_two (w : List ℕ) : code (2 :: w) = (0, (code w).1 :: (code w).2) := by simp [code]

theorem code_rep (m : ℕ) (v : List ℕ) :
    code (List.replicate m 1 ++ v) = ((code v).1 + m, (code v).2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.cons_append, code_one, ih]; simp [Nat.add_assoc]

theorem split_ones : ∀ w : List ℕ, IsWord w →
    ∃ v, w = List.replicate (code w).1 1 ++ v ∧ (code v).1 = 0 ∧ (code v).2 = (code w).2
  | [], _ => ⟨[], rfl, rfl, rfl⟩
  | x :: w, h => by
    rcases isWord_cons.mp h with ⟨rfl | rfl, hw⟩
    · obtain ⟨v, hv, h1, h2⟩ := split_ones w hw
      refine ⟨v, ?_, h1, ?_⟩
      · rw [code_one, List.replicate_succ, List.cons_append, ← hv]
      · rw [h2, code_one]
    · exact ⟨2 :: w, by simp [code_two], by simp [code_two], rfl⟩

theorem code_le_sum : ∀ w : List ℕ, IsWord w → (code w).1 ≤ w.sum
  | [], _ => by simp [code]
  | x :: w, h => by
    rcases isWord_cons.mp h with ⟨rfl | rfl, hw⟩
    · rw [code_one, List.sum_cons]; have := code_le_sum w hw; omega
    · rw [code_two]; simp

theorem isWord_rep (m : ℕ) : IsWord (List.replicate m 1) := by
  intro x hx; rw [List.mem_replicate] at hx; exact Or.inl hx.2

theorem eq_nil_of_sum {w : List ℕ} (hw : IsWord w) (h : w.sum = 0) : w = [] := by
  rcases w with _ | ⟨x, w⟩
  · rfl
  · rcases isWord_cons.mp hw with ⟨rfl | rfl, _⟩ <;> simp at h

/-- All words of sum `n`. -/
def Wf (n : ℕ) : Finset (List ℕ) := (wordsOf n).toFinset

theorem mem_Wf {n : ℕ} {w : List ℕ} : w ∈ Wf n ↔ IsWord w ∧ w.sum = n := by
  rw [Wf, List.mem_toFinset, mem_wordsOf]

/-- Words `2 1^{t_1} … 2 1^{t_r}` of sum `n` with `m ≤ t_1 ≤ … ≤ t_r`. -/
def Bset (m n : ℕ) : Finset (List ℕ) :=
  (Wf n).filter (fun w => (code w).1 = 0 ∧ nondecrFrom m (code w).2 = true)

theorem mem_Bset {m n : ℕ} {w : List ℕ} : w ∈ Bset m n ↔
    (IsWord w ∧ w.sum = n) ∧ (code w).1 = 0 ∧ nondecrFrom m (code w).2 = true := by
  rw [Bset, Finset.mem_filter, mem_Wf]

/-- Ordered words of sum `n`. -/
def Oset (n : ℕ) : Finset (List ℕ) := (Wf n).filter (fun w => ordered w = true)

theorem mem_Oset {n : ℕ} {w : List ℕ} : w ∈ Oset n ↔
    (IsWord w ∧ w.sum = n) ∧ nondecrFrom 0 (code w).2 = true := by
  rw [Oset, Finset.mem_filter, mem_Wf, ordered_eq]

theorem pre_append (m : ℕ) (v : List ℕ) : pre m ++ v = 2 :: (List.replicate m 1 ++ v) := rfl

theorem code_pre (m : ℕ) (v : List ℕ) (hv : (code v).1 = 0) :
    code (pre m ++ v) = (0, m :: (code v).2) := by
  rw [pre_append, code_two, code_rep, hv, Nat.zero_add]

theorem mem_Bset_iff (m n : ℕ) (w : List ℕ) : w ∈ Bset m n ↔
    w ∈ Bset (m + 1) n ∨ (m + 2 ≤ n ∧ ∃ v ∈ Bset m (n - (m + 2)), pre m ++ v = w) := by
  constructor
  · intro h
    rw [mem_Bset] at h
    obtain ⟨⟨hw, hs⟩, h0, hn⟩ := h
    rcases w with _ | ⟨x, w⟩
    · left; rw [mem_Bset]; exact ⟨⟨hw, hs⟩, h0, rfl⟩
    rcases isWord_cons.mp hw with ⟨rfl | rfl, hw'⟩
    · rw [code_one] at h0; simp at h0
    rw [code_two] at hn
    simp only [nondecrFrom, Bool.and_eq_true, decide_eq_true_eq] at hn
    rcases Nat.lt_or_ge m (code w).1 with hlt | hge
    · left; rw [mem_Bset, code_two]
      simp only [nondecrFrom, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hw, hs⟩, trivial, by omega, hn.2⟩
    · right
      have ht : (code w).1 = m := by omega
      obtain ⟨v, hv, hv1, hv2⟩ := split_ones w hw'
      rw [ht] at hv
      have hvw : IsWord v := (isWord_append.mp (hv ▸ hw')).2
      have hsum : (List.replicate m 1 ++ v).sum = w.sum := by rw [← hv]
      simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one] at hsum
      simp only [List.sum_cons] at hs
      refine ⟨by omega, v, ?_, by rw [pre_append, ← hv]⟩
      rw [mem_Bset, hv2]
      exact ⟨⟨hvw, by omega⟩, hv1, ht ▸ hn.2⟩
  · rintro (h | ⟨hmn, v, hv, rfl⟩)
    · rw [mem_Bset] at h ⊢
      exact ⟨h.1, h.2.1, nondecrFrom_mono h.2.2⟩
    · rw [mem_Bset] at hv ⊢
      obtain ⟨⟨hvw, hs⟩, h0, hn⟩ := hv
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [pre_append, isWord_cons, ← List.append_eq]
        exact ⟨Or.inr rfl, isWord_append.mpr ⟨isWord_rep m, hvw⟩⟩
      · rw [pre_append, List.sum_cons, List.sum_append, List.sum_replicate, hs]
        simp; omega
      · rw [code_pre m v h0]
      · rw [code_pre m v h0]
        simp [nondecrFrom, hn]

theorem not_mem_pre (m n : ℕ) (v : List ℕ) (hv : v ∈ Bset m (n - (m + 2))) :
    pre m ++ v ∉ Bset (m + 1) n := by
  rw [mem_Bset] at hv ⊢
  rw [code_pre m v hv.2.1]
  simp [nondecrFrom]

/-- The prefix map `v ↦ 2 1^m v`. -/
def preEmb (m : ℕ) : List ℕ ↪ List ℕ :=
  ⟨(pre m ++ ·), (fun _ _ h => List.append_cancel_left h : Function.Injective (pre m ++ ·))⟩

theorem preEmb_apply (m : ℕ) (v : List ℕ) : preEmb m v = pre m ++ v := rfl

theorem Bset_split {m n : ℕ} (h : m + 2 ≤ n) :
    Bset m n = Bset (m + 1) n ∪ (Bset m (n - (m + 2))).map (preEmb m) := by
  ext w
  rw [mem_Bset_iff, Finset.mem_union, Finset.mem_map]
  simp only [preEmb_apply, h, true_and]

theorem Bset_disj (m n : ℕ) : Disjoint (Bset (m + 1) n) ((Bset m (n - (m + 2))).map (preEmb m)) := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  rw [Finset.mem_map] at hw'
  obtain ⟨v, hv, rfl⟩ := hw'
  exact not_mem_pre m n v hv hw

theorem Bset_eq_succ {m n : ℕ} (h : ¬ m + 2 ≤ n) : Bset m n = Bset (m + 1) n := by
  ext w
  rw [mem_Bset_iff]
  simp [h]

theorem Bset_top {m n : ℕ} (h : n < m + 2) : Bset m n = if n = 0 then {[]} else ∅ := by
  ext w
  rw [mem_Bset]
  constructor
  · rintro ⟨⟨hw, hs⟩, h0, hn⟩
    rcases w with _ | ⟨x, w⟩
    · simp at hs; simp [← hs]
    rcases isWord_cons.mp hw with ⟨rfl | rfl, hw'⟩
    · rw [code_one] at h0; simp at h0
    rw [code_two] at hn
    simp only [nondecrFrom, Bool.and_eq_true, decide_eq_true_eq] at hn
    have := code_le_sum w hw'
    simp only [List.sum_cons] at hs
    omega
  · intro hw
    split_ifs at hw with hn
    · rw [Finset.mem_singleton] at hw
      subst hw hn
      simp [code, nondecrFrom, IsWord]
    · simp at hw

theorem Oset_zero : Oset 0 = Bset 0 0 := by
  ext w
  rw [mem_Oset, mem_Bset]
  constructor
  · rintro ⟨⟨hw, hs⟩, hn⟩
    obtain rfl := eq_nil_of_sum hw hs
    exact ⟨⟨hw, hs⟩, rfl, hn⟩
  · rintro ⟨h, -, hn⟩; exact ⟨h, hn⟩

/-- The map `v ↦ 1 v`. -/
def oneEmb : List ℕ ↪ List ℕ := ⟨(1 :: ·), List.cons_injective⟩

theorem oneEmb_apply (v : List ℕ) : oneEmb v = 1 :: v := rfl

theorem Oset_succ (n : ℕ) : Oset (n + 1) = Bset 0 (n + 1) ∪ (Oset n).map oneEmb := by
  ext w
  rw [Finset.mem_union, Finset.mem_map, mem_Oset, mem_Bset]
  simp only [oneEmb_apply]
  constructor
  · rintro ⟨⟨hw, hs⟩, hn⟩
    by_cases h0 : (code w).1 = 0
    · exact Or.inl ⟨⟨hw, hs⟩, h0, hn⟩
    right
    rcases w with _ | ⟨x, w⟩
    · exact absurd rfl h0
    rcases isWord_cons.mp hw with ⟨rfl | rfl, hw'⟩
    · refine ⟨w, ?_, rfl⟩
      rw [mem_Oset]
      rw [code_one] at hn
      simp only [List.sum_cons] at hs
      exact ⟨⟨hw', by omega⟩, hn⟩
    · rw [code_two] at h0; exact absurd rfl h0
  · rintro (⟨h, -, hn⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨h, hn⟩
    · rw [mem_Oset] at hv
      obtain ⟨⟨hvw, hs⟩, hn⟩ := hv
      refine ⟨⟨isWord_cons.mpr ⟨Or.inl rfl, hvw⟩, by simp [hs]; omega⟩, ?_⟩
      rw [code_one]; exact hn

theorem Oset_disj (n : ℕ) : Disjoint (Bset 0 (n + 1)) ((Oset n).map oneEmb) := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  rw [Finset.mem_map] at hw'
  obtain ⟨v, -, rfl⟩ := hw'
  rw [mem_Bset] at hw
  have := hw.2.1
  simp [oneEmb_apply, code_one] at this

/-! ## The sums over the sets -/

/-- `∑_{w ∈ B(m, n)} wt q w`. -/
def BS (q : Fin 2) (m n : ℕ) : R := ∑ w ∈ Bset m n, wt δ y fv q w

/-- `∑_{w ∈ O_n} wt q w`. -/
def OS (q : Fin 2) (n : ℕ) : R := ∑ w ∈ Oset n, wt δ y fv q w

theorem BS_succ (q : Fin 2) (m n : ℕ) : BS δ y fv q m n = BS δ y fv q (m + 1) n +
    (if m + 2 ≤ n then prodW δ y q (pre m) * BS δ y fv (runW δ q (pre m)) m (n - (m + 2)) else 0) := by
  split_ifs with h
  · rw [BS, Bset_split h, Finset.sum_union (Bset_disj m n), Finset.sum_map, BS, BS, Finset.mul_sum]
    simp only [preEmb_apply, wt_append]
  · rw [BS, Bset_eq_succ h, BS, add_zero]

theorem BS_top (q : Fin 2) {m n : ℕ} (h : n < m + 2) :
    BS δ y fv q m n = if n = 0 then fv q else 0 := by
  rw [BS, Bset_top h]
  split_ifs <;> simp [wt]

theorem OS_zero (q : Fin 2) : OS δ y fv q 0 = BS δ y fv q 0 0 := by rw [OS, BS, Oset_zero]

theorem OS_succ (q : Fin 2) (n : ℕ) :
    OS δ y fv q (n + 1) = BS δ y fv q 0 (n + 1) + y q 0 * OS δ y fv (δ q 0) n := by
  rw [OS, Oset_succ, Finset.sum_union (Oset_disj n), Finset.sum_map, BS, OS, Finset.mul_sum]
  simp only [oneEmb_apply, wt, li_one]

/-! ## Correctness of the arrays -/

theorem build_spec {α : Type} (d : α) (F : Array α → α) (s : ℕ → α) (K : ℕ)
    (hF : ∀ A : Array α, A.size < K → (∀ i < A.size, A.getD i d = s i) → F A = s A.size) :
    ∀ k ≤ K, (build F k).size = k ∧ ∀ i < k, (build F k).getD i d = s i
  | 0, _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | k + 1, hk => by
    obtain ⟨hs, hi⟩ := build_spec d F s K hF k (by omega)
    have hFA := hF (build F k) (by omega) (fun i h => hi i (hs ▸ h))
    refine ⟨by simp [build, hs], fun i hik => ?_⟩
    simp only [build, Array.getD_eq_getD_getElem?, Array.getElem?_push, hs]
    rcases Nat.lt_or_ge i k with h | h
    · rw [ite_cond_eq_false _ _ (by simp; omega), ← Array.getD_eq_getD_getElem?, hi i h]
    · rw [ite_cond_eq_true _ _ (by simp; omega), Option.getD_some, hFA, hs]; congr 1; omega

theorem rowTop_spec (N n : ℕ) (hn : n ≤ N) :
    (rowTop fv N).getD n 0 = mkV fun q => BS δ y fv q (N + 1) n := by
  rw [rowTop, (build_spec 0 _ (fun i => if i = 0 then mkV fv else 0) (N + 1) (fun A _ _ => rfl) (N + 1)
    le_rfl).2 n (by omega)]
  simp only [BS_top δ y fv _ (show n < N + 1 + 2 by omega)]
  split_ifs <;> rfl

theorem rows_spec (N : ℕ) : ∀ k ≤ N + 1, ∀ n ≤ N,
    (rows δ y fv N k).getD n 0 = mkV fun q => BS δ y fv q (N + 1 - k) n
  | 0, _, n, hn => rowTop_spec δ y fv N n hn
  | k + 1, hk, n, hn => by
    have hm : N + 1 - (k + 1) = N - k := by omega
    have hm1 : N + 1 - k = N - k + 1 := by omega
    have ih := rows_spec N k (by omega)
    rw [hm1] at ih
    rw [hm, rows, rowStep]
    refine (build_spec 0 _ (fun i => mkV fun q => BS δ y fv q (N - k) i) (N + 1)
      (fun A hA hi => ?_) (N + 1) le_rfl).2 n (by omega)
    simp only [rowF]
    rw [ih A.size (by omega)]
    simp only [mkV]
    rw [BS_succ δ y fv 0 (N - k), BS_succ δ y fv 1 (N - k)]
    split_ifs with h
    · rw [hi _ (by omega), pick_mkV, pick_mkV]
    · simp

theorem osIter_spec (N : ℕ) : ∀ n ≤ N,
    osIter δ y (rows δ y fv N (N + 1)) n = mkV fun q => OS δ y fv q n
  | 0, _ => by
    rw [osIter, rows_spec δ y fv N (N + 1) le_rfl 0 (Nat.zero_le _), Nat.sub_self]
    simp only [OS_zero]
  | n + 1, hn => by
    rw [osIter, osIter_spec N n (by omega), rows_spec δ y fv N (N + 1) le_rfl (n + 1) hn,
      Nat.sub_self]
    simp only [pick_mkV]
    simp only [mkV, OS_succ]

theorem nodup_wordsOf : ∀ n, (wordsOf n).Nodup
  | 0 => by simp [wordsOf]
  | 1 => by simp [wordsOf]
  | n + 2 => by
    rw [wordsOf, List.nodup_append]
    refine ⟨(nodup_wordsOf (n + 1)).map fun _ _ h => List.cons_injective h,
      (nodup_wordsOf n).map fun _ _ h => List.cons_injective h, ?_⟩
    simp

theorem sum_filter_split (g : List ℕ → R) (p : List ℕ → Bool) : ∀ L : List (List ℕ),
    (L.map g).sum = ((L.filter p).map g).sum + ((L.filter fun w => !p w).map g).sum
  | [] => by simp
  | x :: L => by
    rw [List.map_cons, List.sum_cons, sum_filter_split g p L]
    cases h : p x <;> simp [List.filter_cons, h] <;> ring

theorem total_eq (N : ℕ) :
    total δ y fv N = (((wordsOf N).filter fun w => !ordered w).map (wt δ y fv 0)).sum := by
  have h := sum_filter_split (wt δ y fv 0) ordered (wordsOf N)
  have ho : OS δ y fv 0 N = (((wordsOf N).filter ordered).map (wt δ y fv 0)).sum := by
    rw [OS, ← List.sum_toFinset _ ((nodup_wordsOf N).filter _)]
    congr 1
    ext w
    simp [Oset, Wf]
  rw [total, swIter_spec, osIter_spec δ y fv N N le_rfl, pick_mkV, pick_mkV, ho]
  change SWs δ y fv 0 N - _ = _
  rw [SWs, h]
  ring

end Proofs

/-! ## The certificate -/

theorem ev_count (s : List ℕ → ZMod 5) : ∀ L : List (List ℕ),
    ev (fun r : Fin 5 => ((L.filter (fun w => (s w).val = r)).length : ℤ)) zeta =
      (L.map fun w => chi (s w)).sum
  | [] => by simp [ev]
  | x :: L => by
    rw [List.map_cons, List.sum_cons, ← ev_count s L]
    have hx : chi (s x) = ∑ r : Fin 5, (if (s x).val = r then 1 else 0 : R) * zeta ^ (r : ℕ) := by
      rw [Finset.sum_eq_single (⟨(s x).val, ZMod.val_lt _⟩ : Fin 5)]
      · simp [chi]
      · intro b _ hb
        rw [ite_cond_eq_false _ _ (eq_false fun h => hb (Fin.ext h.symm)), zero_mul]
      · simp
    rw [hx, ev, ev, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : (s x).val = r <;> simp [List.filter_cons, h] <;> ring

theorem sum_lin (y : Fin 2 → Fin 2 → R) (fv : Fin 2 → R) (L : List (List ℕ)) :
    (L.map (wt δ y fv 0)).sum =
      fv 0 * (L.map (wt δ y ev0 0)).sum + fv 1 * (L.map (wt δ y ev1 0)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, wt_lin δ y fv 0 x]; ring

end Crank.K125.Auto
