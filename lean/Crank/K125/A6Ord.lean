import Crank.K125.A6Count
/-! # K125, automata with `s + 1` states: the counts of the ordered words, forward (correctness of `ordCounts`)

`C(k, n)` is the set of ordered words of weight `n` whose tails are all `< k`. A word of `C(k + 1, n)` either is in
`C(k, n)` or ends with its last block `2 1^k` (`Cset_split`); `C(0, n) = {1^n}` and `C(n, n) = O_n`. The forward
programme `CrankFast.rowsO` follows this recursion (`rowsO_spec`), so `ordCounts N` counts the ordered words of
weight `N` by final state and residue, and `eCounts N` those of `E_N`. -/
namespace Crank.K125.A6Ord
open Crank Crank.K125 CrankFast Crank.K125.A6Count

/-! ## Nondecreasing lists -/

theorem nondecrFrom_le : ∀ (m : ℕ) (τ : List ℕ), Auto.nondecrFrom m τ = true → ∀ t ∈ τ, m ≤ t
  | _, [], _, t, ht => absurd ht (List.not_mem_nil)
  | m, a :: τ, h, t, ht => by
    simp only [Auto.nondecrFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.1
    · exact le_trans h.1 (nondecrFrom_le a τ h.2 t ht)

theorem nondecr_head_le {a : ℕ} {τ : List ℕ} (h : nondecr (a :: τ) = true) : ∀ t ∈ τ, a ≤ t :=
  nondecrFrom_le a τ (by rw [← Auto.nondecr_cons]; exact h)

theorem nondecr_tail {a : ℕ} : ∀ {τ : List ℕ}, nondecr (a :: τ) = true → nondecr τ = true
  | [], _ => rfl
  | b :: l, h => by
    simp only [nondecr, Bool.and_eq_true] at h
    exact h.2

theorem nondecr_append_single (k : ℕ) : ∀ τ : List ℕ, nondecr τ = true → (∀ t ∈ τ, t ≤ k) →
    nondecr (τ ++ [k]) = true
  | [], _, _ => rfl
  | [a], _, h => by simp [nondecr, h a (by simp)]
  | a :: b :: l, hn, h => by
    simp only [List.cons_append, nondecr, Bool.and_eq_true, decide_eq_true_eq] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have := nondecr_append_single k (b :: l) hn.2 (fun t ht => h t (List.mem_cons_of_mem a ht))
    simpa using this

theorem nondecr_of_append_single (k : ℕ) : ∀ τ : List ℕ, nondecr (τ ++ [k]) = true → nondecr τ = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    simp only [List.cons_append, nondecr, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, nondecr_of_append_single k (b :: l) (by simpa using h.2)⟩

/-- In a nondecreasing list bounded by `k` that contains `k`, the last term is `k`. -/
theorem last_eq_of_mem (k : ℕ) : ∀ τ : List ℕ, nondecr τ = true → (∀ t ∈ τ, t ≤ k) → k ∈ τ →
    ∃ τ', τ = τ' ++ [k]
  | [], _, _, hk => absurd hk List.not_mem_nil
  | [a], _, _, hk => ⟨[], by rw [List.mem_singleton] at hk; rw [hk]; rfl⟩
  | a :: b :: l, hn, h, hk => by
    have hn' := nondecr_tail hn
    by_cases hk' : k ∈ b :: l
    · obtain ⟨τ', hτ⟩ := last_eq_of_mem k (b :: l) hn' (fun t ht => h t (List.mem_cons_of_mem a ht)) hk'
      exact ⟨a :: τ', by rw [hτ]; rfl⟩
    · have ha : a = k := by
        rcases List.mem_cons.mp hk with h1 | h1
        · exact h1.symm
        · exact absurd h1 hk'
      have hb : b = k := le_antisymm (h b (by simp)) (ha ▸ nondecr_head_le hn b (by simp))
      exact absurd (hb ▸ List.mem_cons_self) hk'

/-! ## Words and their last block -/

theorem code_append_pre (k : ℕ) : ∀ u : List ℕ,
    code (u ++ Auto.pre k) = ((code u).1, (code u).2 ++ [k])
  | [] => by
    have := Auto.code_pre k [] rfl
    simpa [code] using this
  | x :: u => by
    have ih := code_append_pre k u
    by_cases hx : x = 2
    · subst hx; simp only [List.cons_append, Auto.code_two, ih]
    · simp only [List.cons_append, code, hx, ↓reduceIte, ih]

theorem ones_of_code : ∀ v : List ℕ, IsWord v → (code v).2 = [] → v = List.replicate (code v).1 1
  | [], _, _ => rfl
  | x :: v, hw, h => by
    rcases isWord_cons.mp hw with ⟨rfl | rfl, hv⟩
    · rw [Auto.code_one] at h ⊢
      rw [List.replicate_succ, ← ones_of_code v hv h]
    · rw [Auto.code_two] at h; simp at h

/-- **The last block**: a word whose tails end with `k` is `u 2 1^k`. -/
theorem split_last (k : ℕ) : ∀ (w : List ℕ) (τ' : List ℕ), IsWord w → (code w).2 = τ' ++ [k] →
    ∃ u, w = u ++ Auto.pre k ∧ code u = ((code w).1, τ')
  | [], τ', _, h => by simp [code] at h
  | x :: w, τ', hw, h => by
    rcases isWord_cons.mp hw with ⟨rfl | rfl, hw'⟩
    · rw [Auto.code_one] at h
      obtain ⟨u, rfl, hu⟩ := split_last k w τ' hw' h
      exact ⟨1 :: u, rfl, by rw [Auto.code_one, hu, Auto.code_one, code_append_pre]⟩
    · rw [Auto.code_two] at h
      rcases τ' with _ | ⟨t0, τ''⟩
      · simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        refine ⟨[], ?_, by simp [code]⟩
        rw [ones_of_code w hw' h2, h1]; rfl
      · simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        obtain ⟨u, rfl, hu⟩ := split_last k w τ'' hw' h2
        refine ⟨2 :: u, rfl, ?_⟩
        simp only [Auto.code_two, hu, h1]

theorem tail_le_sum : ∀ w : List ℕ, IsWord w → ∀ t ∈ (code w).2, t + 2 ≤ w.sum
  | [], _, t, ht => by simp [code] at ht
  | x :: w, hw, t, ht => by
    rcases isWord_cons.mp hw with ⟨rfl | rfl, hw'⟩
    · rw [Auto.code_one] at ht
      have := tail_le_sum w hw' t ht
      simp only [List.sum_cons]; omega
    · rw [Auto.code_two] at ht
      simp only [List.sum_cons]
      rcases List.mem_cons.mp ht with rfl | ht
      · have := Auto.code_le_sum w hw'; omega
      · have := tail_le_sum w hw' t ht; omega

theorem isWord_pre (k : ℕ) : IsWord (Auto.pre k) := by
  rw [Auto.pre, isWord_cons]; exact ⟨Or.inr rfl, Auto.isWord_rep k⟩

theorem sum_pre (k : ℕ) : (Auto.pre k).sum = k + 2 := by
  simp [Auto.pre, List.sum_replicate]; omega

/-! ## The sets `C(k, n)` -/

/-- Ordered words of weight `n` with all tails `< k`. -/
def Cset (k n : ℕ) : Finset (List ℕ) :=
  (Auto.Wf n).filter (fun w => ordered w = true ∧ ∀ t ∈ (code w).2, t < k)

theorem mem_Cset {k n : ℕ} {w : List ℕ} : w ∈ Cset k n ↔
    (IsWord w ∧ w.sum = n) ∧ nondecr (code w).2 = true ∧ ∀ t ∈ (code w).2, t < k := by
  rw [Cset, Finset.mem_filter, Auto.mem_Wf]; rfl

theorem Cset_zero (n : ℕ) : Cset 0 n = {List.replicate n 1} := by
  ext w
  rw [mem_Cset, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hw, hs⟩, -, ht⟩
    have h2 : (code w).2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun t h => absurd (ht t h) (by omega)
    have hw' := ones_of_code w hw h2
    rw [hw'] at hs ⊢
    simp [List.sum_replicate] at hs
    rw [hs]
  · rintro rfl
    refine ⟨⟨Auto.isWord_rep n, by simp [List.sum_replicate]⟩, ?_, ?_⟩ <;>
    · have := Auto.code_rep n []
      simp only [List.append_nil] at this
      simp [this, code, nondecr]

theorem Oset_eq_Cset (n : ℕ) : Auto.Oset n = Cset n n := by
  ext w
  rw [Auto.mem_Oset, mem_Cset, ← Auto.ordered_eq]
  constructor
  · rintro ⟨⟨hw, hs⟩, ho⟩
    exact ⟨⟨hw, hs⟩, ho, fun t ht => by have := tail_le_sum w hw t ht; omega⟩
  · rintro ⟨h, ho, -⟩; exact ⟨h, ho⟩

/-- The suffix map `u ↦ u 2 1^k`. -/
def sufEmb (k : ℕ) : List ℕ ↪ List ℕ :=
  ⟨(· ++ Auto.pre k), fun _ _ h => List.append_cancel_right h⟩

theorem sufEmb_apply (k : ℕ) (u : List ℕ) : sufEmb k u = u ++ Auto.pre k := rfl

theorem mem_Cset_succ (k n : ℕ) (w : List ℕ) : w ∈ Cset (k + 1) n ↔
    w ∈ Cset k n ∨ (k + 2 ≤ n ∧ ∃ u ∈ Cset (k + 1) (n - (k + 2)), u ++ Auto.pre k = w) := by
  constructor
  · intro h
    rw [mem_Cset] at h
    obtain ⟨⟨hw, hs⟩, hn, ht⟩ := h
    by_cases hk : ∀ t ∈ (code w).2, t < k
    · exact Or.inl (mem_Cset.mpr ⟨⟨hw, hs⟩, hn, hk⟩)
    right
    push Not at hk
    obtain ⟨t, htm, htk⟩ := hk
    have htk' : t = k := by have := ht t htm; omega
    subst htk'
    obtain ⟨τ', hτ⟩ := last_eq_of_mem t (code w).2 hn (fun x hx => by have := ht x hx; omega) htm
    obtain ⟨u, rfl, hu⟩ := split_last t w τ' hw hτ
    have hsu : u.sum + (t + 2) = n := by rw [← hs, List.sum_append, sum_pre]
    refine ⟨by omega, u, ?_, rfl⟩
    rw [mem_Cset, hu]
    refine ⟨⟨(isWord_append.mp hw).1, by omega⟩, nondecr_of_append_single t τ' (hτ ▸ hn), fun x hx => ?_⟩
    exact ht x (by rw [hτ]; exact List.mem_append_left _ hx)
  · rintro (h | ⟨hkn, u, hu, rfl⟩)
    · rw [mem_Cset] at h ⊢
      exact ⟨h.1, h.2.1, fun t ht => by have := h.2.2 t ht; omega⟩
    · rw [mem_Cset] at hu ⊢
      obtain ⟨⟨huw, hs⟩, hn, ht⟩ := hu
      rw [code_append_pre]
      refine ⟨⟨isWord_append.mpr ⟨huw, isWord_pre k⟩, by rw [List.sum_append, sum_pre]; omega⟩,
        nondecr_append_single k _ hn (fun t h => by have := ht t h; omega), fun t h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact ht t h
      · simp at h; omega

theorem Cset_split {k n : ℕ} (h : k + 2 ≤ n) :
    Cset (k + 1) n = Cset k n ∪ (Cset (k + 1) (n - (k + 2))).map (sufEmb k) := by
  ext w
  rw [mem_Cset_succ, Finset.mem_union, Finset.mem_map]
  simp only [sufEmb_apply, h, true_and]

theorem Cset_disj (k n : ℕ) : Disjoint (Cset k n) ((Cset (k + 1) (n - (k + 2))).map (sufEmb k)) := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  rw [Finset.mem_map] at hw'
  obtain ⟨u, -, rfl⟩ := hw'
  rw [mem_Cset, sufEmb_apply, code_append_pre] at hw
  have := hw.2.2 k (by simp)
  omega

theorem Cset_eq_succ {k n : ℕ} (h : ¬ k + 2 ≤ n) : Cset (k + 1) n = Cset k n := by
  ext w
  rw [mem_Cset_succ]
  simp [h]

/-! ## Counts on `C(k, n)` -/

section Counts
variable {s : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5)

/-- Words of `C(k, n)` that run from 0 to `p` with weight sum `j`. -/
def FC (k n : ℕ) (p : Fin (s + 1)) (j : Fin 5) : Z :=
  ∑ w ∈ Cset k n, if runW δ 0 w = p ∧ csum δ c 0 w = j then 1 else 0

theorem FC_zero (n : ℕ) (p : Fin (s + 1)) (j : Fin 5) :
    FC δ c 0 n p j =
      if runW δ 0 (List.replicate n 1) = p ∧ csum δ c 0 (List.replicate n 1) = j then 1 else 0 := by
  rw [FC, Cset_zero, Finset.sum_singleton]

theorem FC_eq_succ {k n : ℕ} (h : ¬ k + 2 ≤ n) (p : Fin (s + 1)) (j : Fin 5) :
    FC δ c (k + 1) n p j = FC δ c k n p j := by
  rw [FC, Cset_eq_succ h, FC]

theorem FC_succ {k n : ℕ} (h : k + 2 ≤ n) (p : Fin (s + 1)) (j : Fin 5) :
    FC δ c (k + 1) n p j = FC δ c k n p j + ∑ q : Fin (s + 1),
      if runW δ q (Auto.pre k) = p then FC δ c (k + 1) (n - (k + 2)) q (j - csum δ c q (Auto.pre k)) else 0 := by
  rw [FC, Cset_split h, Finset.sum_union (Cset_disj k n), Finset.sum_map, ← FC]
  congr 1
  have hu : ∀ u : List ℕ, (if runW δ 0 (sufEmb k u) = p ∧ csum δ c 0 (sufEmb k u) = j then (1 : Z) else 0) =
      ∑ q : Fin (s + 1), if runW δ q (Auto.pre k) = p then
        (if runW δ 0 u = q ∧ csum δ c 0 u = j - csum δ c q (Auto.pre k) then 1 else 0) else 0 := by
    intro u
    rw [Finset.sum_eq_single (runW δ 0 u)]
    · rw [sufEmb_apply, runW_append, csum_append]
      by_cases hp : runW δ (runW δ 0 u) (Auto.pre k) = p
      · simp only [hp, true_and, ↓reduceIte]
        congr 1
        exact propext ⟨fun h => eq_sub_of_add_eq h, fun h => by rw [h]; abel⟩
      · simp [hp]
    · intro q _ hq
      split_ifs with h1 h2 <;> first | rfl | exact absurd h2.1.symm hq
    · simp
  rw [Finset.sum_congr rfl fun u _ => hu u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

end Counts

/-! ## The programme -/

section Prog
variable {s : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5)

theorem build_pred {α : Type} (d : α) (F : Array α → α) (P : ℕ → α → Prop) (K : ℕ)
    (hF : ∀ A : Array α, A.size < K → (∀ i < A.size, P i (A.getD i d)) → P A.size (F A)) :
    ∀ k ≤ K, (CrankFast.build F k).size = k ∧ ∀ i < k, P i ((CrankFast.build F k).getD i d)
  | 0, _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | k + 1, hk => by
    obtain ⟨hs, hi⟩ := build_pred d F P K hF k (by omega)
    have hFA := hF (CrankFast.build F k) (by omega) (fun i h => hi i (hs ▸ h))
    refine ⟨by simp [CrankFast.build, hs], fun i hik => ?_⟩
    simp only [CrankFast.build, Array.getD_eq_getD_getElem?, Array.getElem?_push, hs]
    rcases Nat.lt_or_ge i k with h | h
    · rw [ite_cond_eq_false _ _ (by simp; omega), ← Array.getD_eq_getD_getElem?]; exact hi i h
    · rw [ite_cond_eq_true _ _ (by simp; omega), Option.getD_some]
      obtain rfl : i = k := by omega
      rwa [hs] at hFA

theorem vf_onesV (n : ℕ) (p : Fin (s + 1)) (j : Fin 5) :
    vf ((onesV δ c n)[p.1]'p.2) j =
      if runW δ 0 (List.replicate n 1) = p ∧ csum δ c 0 (List.replicate n 1) = j then 1 else 0 := by
  simp only [onesV, Vector.getElem_set]
  by_cases hp : runW δ 0 (List.replicate n 1) = p
  · simp only [hp, ↓reduceIte, true_and, vf_rot]
    have := vf_startA (s := s) 0 (j - csum δ c 0 (List.replicate n 1))
    simp only [startA, Vector.getElem_set, ↓reduceIte, true_and, Fin.val_zero] at this
    rw [this]
    by_cases hj : csum δ c 0 (List.replicate n 1) = j
    · simp [hj]
    · have hj' : j - csum δ c 0 (List.replicate n 1) ≠ 0 := fun h => hj (sub_eq_zero.mp h).symm
      simp [hj, hj']
  · have hp' : (runW δ 0 (List.replicate n 1)).1 ≠ p.1 := fun h => hp (Fin.ext h)
    simp [hp, hp', zeroA, Vector.getElem_replicate, vf_z]

theorem rowsO_spec (N : ℕ) : ∀ k, (rowsO δ c N k).size = N + 1 ∧
    ∀ n ≤ N, ∀ (p : Fin (s + 1)) (j : Fin 5),
      vf (((rowsO δ c N k).getD n zeroA)[p.1]'p.2) j = FC δ c k n p j
  | 0 => by
    refine ⟨by simp [rowsO], fun n hn p j => ?_⟩
    have hlt : n < (rowsO δ c N 0).size := by simp [rowsO]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [rowsO, Array.getElem_ofFn]
    rw [vf_onesV, FC_zero]
  | k + 1 => by
    obtain ⟨hsz, ih⟩ := rowsO_spec N k
    simp only [rowsO, rowO]
    refine (fun H => ⟨H.1, fun n hn p j => H.2 n (by omega) p j⟩) (build_pred zeroA _ (fun n (v : Vector V5 (s + 1)) =>
        ∀ (p : Fin (s + 1)) (j : Fin 5), vf (v[p.1]'p.2) j = FC δ c (k + 1) n p j) (N + 1)
      (fun A hA hi => ?_) (N + 1) le_rfl)
    intro p j
    split_ifs with h
    · rw [pushA_spec, ih A.size (by omega), FC_succ δ c h]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Vector.getElem_ofFn, Fin.eta, Fin.is_lt, true_and, show CrankFast.pre k = Auto.pre k from rfl]
      split_ifs
      · exact hi _ (by omega) q _
      · rfl
    · rw [ih A.size (by omega), FC_eq_succ δ c h]

/-- **The ordered words**: entry `p`, component `j` of `ordCounts N` counts the ordered words of weight `N` that run
from 0 to `p` with weight sum `j`. -/
theorem ordCounts_spec (N : ℕ) (p : Fin (s + 1)) (j : Fin 5) :
    vf ((ordCounts N δ c)[p.1]'p.2) j =
      ∑ w ∈ Auto.Oset N, if runW δ 0 w = p ∧ csum δ c 0 w = j then 1 else 0 := by
  rw [ordCounts, ((rowsO_spec δ c N N).2 N le_rfl p j), FC, Oset_eq_Cset]

end Prog

/-! ## The exact check is sound -/

section Exact
variable {s : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5)

theorem vf_neg (u : V5) (j : Fin 5) : vf u.neg j = - vf u j := by
  fin_cases j <;> (show φ (0 - _) = _; rw [φ_sub, φ_zero, zero_sub]; rfl)

theorem eCounts_vf (N : ℕ) (p : Fin (s + 1)) (j : Fin 5) :
    vf ((eCounts N δ c)[p.1]'p.2) j =
      (cnt δ c N p j : Z) - ∑ w ∈ Auto.Oset N, if runW δ 0 w = p ∧ csum δ c 0 w = j then 1 else 0 := by
  simp only [eCounts, Vector.getElem_ofFn]
  rw [vf_add, vf_neg, counts_vf, ordCounts_spec, sub_eq_add_neg]

theorem loop_sumU (U : Vector V5 (s + 1)) (f' : Fin (s + 1) → Fin 5) (hf : f' 0 = 0) (i : Fin 4) :
    φ (cx ((gtab U).getD 0 V5.z) i) +
        chosen (gtab U) (fun k => if h : k < s + 1 then f' ⟨k, h⟩ else 0) s 1 i =
      ∑ q : Fin (s + 1), (vf (U[q.1]'q.2) (i.succ - f' q) - vf (U[q.1]'q.2) (0 - f' q)) := by
  rw [Fin.sum_univ_succ]
  congr 1
  · have h0 := gtab_get U 0 0
    simp only [Fin.val_zero, mul_zero, add_zero] at h0
    rw [h0, φ_dif, hf]
    rfl
  · rw [chosen, Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht : 1 + t.1 < s + 1 := by omega
    simp only [ht, ↓reduceDIte]
    rw [gtab_get U ⟨1 + t.1, ht⟩ (f' ⟨1 + t.1, ht⟩), φ_dif]
    have hs : (⟨1 + t.1, ht⟩ : Fin (s + 1)) = t.succ := Fin.ext (by simp [Fin.val_succ]; omega)
    rw [hs]

theorem sum_ind_countP {α : Type*} (b : α → Bool) : ∀ L : List α,
    ((L.map fun w => if b w then (1 : Z) else 0).sum) = ((L.countP b : ℕ) : Z)
  | [] => by simp
  | a :: L => by
    simp only [List.map_cons, List.sum_cons, List.countP_cons, sum_ind_countP b L, Nat.cast_add]
    cases b a <;> simp [add_comm]

/-- Sums over `O_N` as counts over the words of weight `N`. -/
theorem sum_Oset (N : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    (∑ w ∈ Auto.Oset N, if P w then (1 : Z) else 0) =
      (((wordsOf N).countP fun w => ordered w && decide (P w) : ℕ) : Z) := by
  rw [Auto.Oset, Auto.Wf, Finset.sum_filter, List.sum_toFinset _ (Auto.nodup_wordsOf N),
    ← sum_ind_countP]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  by_cases h1 : ordered w = true <;> by_cases h2 : P w <;> simp [h1, h2]

/-- **The exact check is sound.** -/
theorem exact_sound (hp : exactOK 124 δ c = true) (f : Fin (s + 1) → Fin 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter fun w => (AutoK.stat δ c f w).val = r).length : ℤ)) := by
  intro H
  set f' : Fin (s + 1) → Fin 5 := fun q => f q - f 0 with hf'
  have hf0 : f' 0 = 0 := by simp [hf']
  set v : List ℕ → Fin 5 := fun w => csum δ c 0 w + f' (runW δ 0 w) with hv
  have hstat : ∀ w, AutoK.stat δ c f w = v w + f 0 := by
    intro w
    show AutoK.statFrom δ c f 0 w = _
    rw [statFrom_eq]
    simp only [hv, hf']
    abel
  set e : Fin 5 → ℕ := fun j => (wordsOf 124).countP fun w => !ordered w && decide (v w = j) with he
  set o : Fin 5 → ℕ := fun j => (wordsOf 124).countP fun w => ordered w && decide (v w = j) with ho
  have hE : ∀ r : Fin 5, (Auto.E124.filter fun w => (AutoK.stat δ c f w).val = r).length = e (r - f 0) := by
    intro r
    rw [Auto.E124, ← List.countP_eq_length_filter, List.countP_filter, he]
    congr 1
    funext w
    rw [Bool.and_comm, hstat]
    congr 2
    apply propext
    constructor
    · intro h; have : v w + f 0 = r := Fin.ext h; rw [← this]; abel
    · intro h; rw [h, sub_add_cancel]; rfl
  have heq : ∀ j, e j = e 0 := by
    intro j
    have := H (j + f 0) (0 + f 0)
    dsimp only at this
    rw [hE, hE, add_sub_cancel_right, add_sub_cancel_right] at this
    exact_mod_cast this
  have hX : ∀ j, (wordsOf 124).countP (fun w => decide (v w = j)) = e j + o j := by
    intro j
    rw [countP_split _ (fun w => ordered w), add_comm]
  have hO : ∀ j, ∑ q : Fin (s + 1), (∑ w ∈ Auto.Oset 124,
      if runW δ 0 w = q ∧ csum δ c 0 w = j - f' q then (1 : Z) else 0) = (o j : Z) := by
    intro j
    rw [Finset.sum_comm, ho, ← sum_Oset 124 (fun w => v w = j)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (runW δ 0 w)]
    · simp only [true_and, hv]
      congr 1
      exact propext ⟨fun h => by rw [h]; abel, fun h => eq_sub_of_add_eq h⟩
    · intro q _ hq; simp [Ne.symm hq]
    · simp
  have hsum : ∀ j, ∑ q : Fin (s + 1), vf ((eCounts 124 δ c)[q.1]'q.2) (j - f' q) = (e j : Z) := by
    intro j
    simp only [eCounts_vf]
    rw [Finset.sum_sub_distrib, sum_cnt, hO, hX]
    push_cast; ring
  have hok : ∀ (x : UInt64) (D : ℤ), D = 0 → φ x = D → (x == 0) = true := by
    rintro x D rfl h
    have h' : ((x.toNat : ℕ) : Z) = ((0 : ℕ) : Z) := by rw [← φ, h]; simp
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    have hx := UInt64.toNat_lt x
    rw [Nat.mod_eq_of_lt hx] at h'
    simp only [beq_iff_eq]
    exact UInt64.toNat_inj.mp (by simpa using h')
  refine fl_spec (fun x => x == 0) (fun D => D = 0) hok (gtab (eCounts 124 δ c)) s 1 _ _ _ _ hp
    (fun k => if h : k < s + 1 then f' ⟨k, h⟩ else 0) (fun _ => 0) (fun _ => rfl) ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (have h := loop_sumU (eCounts 124 δ c) f' hf0 0; simp only [cx0] at h; rw [h])
    | (have h := loop_sumU (eCounts 124 δ c) f' hf0 1; simp only [cx1] at h; rw [h])
    | (have h := loop_sumU (eCounts 124 δ c) f' hf0 2; simp only [cx2] at h; rw [h])
    | (have h := loop_sumU (eCounts 124 δ c) f' hf0 3; simp only [cx3] at h; rw [h])
    rw [Finset.sum_sub_distrib, hsum, hsum 0, heq (Fin.succ _)]
    push_cast
    ring

/-- **The check of a pair is sound**: if `checkPair 124 δ c` passes, no final weight makes the statistic of
`(δ, c, f)` read from the left equidistributed mod 5 on `E_124`. -/
theorem checkPair_sound (hp : checkPair 124 δ c = true) (f : Fin (s + 1) → Fin 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter fun w => (AutoK.stat δ c f w).val = r).length : ℤ)) := by
  rcases Bool.or_eq_true_iff.mp hp with h | h
  · exact pref_sound δ c h f
  · exact exact_sound δ c h f

end Exact

end Crank.K125.A6Ord
