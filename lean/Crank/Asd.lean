import Crank.Count
/-!
Parole ordinate e partizioni (preprint §2): la biiezione `Ψ` porta il rank `rk` della parola nel rank di Dyson della
partizione. Il teorema di Atkin e Swinnerton-Dyer entra qui come assioma, enunciato sulle `Nat.Partition` di Mathlib.
-/
namespace Crank

/-- Il rank di Dyson: parte massima meno numero di parti. -/
def drank {n : ℕ} (π : Nat.Partition n) : ℤ := (π.parts.sup : ℤ) - (Multiset.card π.parts : ℤ)

/-- **Teorema di Atkin e Swinnerton-Dyer** (A. O. L. Atkin, P. Swinnerton-Dyer, *Some properties of partitions*,
Proc. London Math. Soc. (3) 4 (1954) 84–106, https://doi.org/10.1112/plms/s3-4.1.84): per `n ≡ 4 (mod 5)` le cinque
classi del rank di Dyson modulo 5 hanno la stessa taglia. È l'unica ipotesi matematica non dimostrata qui (a parte
la fiducia nel compilatore per i controlli `native_decide`). -/
axiom atkin_swinnerton_dyer (n : ℕ) (hn : n % 5 = 4) (i : ℕ) (hi : i < 5) :
    5 * (Finset.univ.filter (fun π : Nat.Partition n => (drank π % 5).toNat = i)).card =
      Fintype.card (Nat.Partition n)

/-- Le parti di `Ψ(w)`: `a` parti 1 e le parti `t + 2`. -/
def psParts (w : List ℕ) : Multiset ℕ :=
  Multiset.replicate ((runs w).headD 0) 1 + (((runs w).tail.map (· + 2) : List ℕ) : Multiset ℕ)

theorem sum_map_add2 (l : List ℕ) : (l.map (· + 2)).sum = l.sum + 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]; ring

theorem psParts_sum (w : List ℕ) (hw : IsWord w) : (psParts w).sum = w.sum := by
  rw [runs_sum w hw]
  obtain ⟨a, t, e⟩ := runs_cons_eq w
  simp only [psParts, e, List.headD_cons, List.tail_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
    mul_one, Multiset.sum_coe, sum_map_add2, List.sum_cons, List.length_cons]
  omega

theorem psParts_pos (w : List ℕ) : ∀ {x}, x ∈ psParts w → 0 < x := by
  intro x hx
  simp only [psParts, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_coe, List.mem_map] at hx
  rcases hx with ⟨_, rfl⟩ | ⟨t, _, rfl⟩ <;> omega

/-- `Ψ`, per una parola di somma `n`. -/
def psi (n : ℕ) (w : List ℕ) (hw : IsWord w) (hs : w.sum = n) : Nat.Partition n :=
  ⟨psParts w, psParts_pos w, by rw [psParts_sum w hw, hs]⟩

theorem runs_inj : ∀ u v : List ℕ, IsWord u → IsWord v → runs u = runs v → u = v
  | [], [], _, _, _ => rfl
  | [], x :: v, _, hv, h => by
    obtain ⟨hx, _⟩ := isWord_cons.mp hv
    obtain ⟨a, t, e⟩ := runs_cons_eq v
    rcases hx with rfl | rfl <;> simp [runs, e] at h
  | x :: u, [], hu, _, h => by
    obtain ⟨hx, _⟩ := isWord_cons.mp hu
    obtain ⟨a, t, e⟩ := runs_cons_eq u
    rcases hx with rfl | rfl <;> simp [runs, e] at h
  | x :: u, y :: v, hu, hv, h => by
    obtain ⟨hx, hu'⟩ := isWord_cons.mp hu
    obtain ⟨hy, hv'⟩ := isWord_cons.mp hv
    obtain ⟨a, t, e⟩ := runs_cons_eq u
    obtain ⟨b, t', e'⟩ := runs_cons_eq v
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [runs, e, e'] at h
    · rw [runs_inj u v hu' hv' (by rw [e, e', h.1, h.2])]
    · rw [runs_inj u v hu' hv' (by rw [e, e', h.1, h.2])]

theorem ordered_chain (w : List ℕ) (h : ordered w = true) : (runs w).tail.IsChain (· ≤ ·) := by
  rw [ordered_runs, nondecr_iff] at h; exact h

theorem sup_replicate_one (a : ℕ) (ha : 0 < a) : (Multiset.replicate a 1).sup = 1 := by
  apply le_antisymm
  · apply Multiset.sup_le.mpr; intro b hb; rw [Multiset.eq_of_mem_replicate hb]
  · apply Multiset.le_sup; exact Multiset.mem_replicate.mpr ⟨ha.ne', rfl⟩

/-- `Ψ` porta `rk` nel rank di Dyson. -/
theorem drank_psi (n : ℕ) (hn : 1 ≤ n) (w : List ℕ) (hw : IsWord w) (hs : w.sum = n) (ho : ordered w = true) :
    drank (psi n w hw hs) = rk w := by
  have hc := ordered_chain w ho
  unfold drank psi rk
  simp only
  rw [code_eq]
  obtain ⟨a, t, e⟩ := runs_cons_eq w
  rw [e] at hc
  simp only [e, List.headD_cons, List.tail_cons, psParts] at hc ⊢
  rcases t.eq_nil_or_concat with rfl | ⟨t', z, rfl⟩
  · have h1 := runs_sum_of_tail_nil w hw (by rw [e]; rfl)
    rw [e] at h1; simp only [List.cons.injEq, and_true] at h1
    simp only [List.map_nil, Multiset.coe_nil, add_zero, List.getLast?_nil, Multiset.card_replicate]
    rw [sup_replicate_one a (by omega), ← h1]; simp
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have hsup : (Multiset.replicate a 1 + ((((t' ++ [z]).map (· + 2)) : List ℕ) : Multiset ℕ)).sup = z + 2 := by
      apply le_antisymm
      · apply Multiset.sup_le.mpr
        intro b hb
        simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_coe, List.mem_map] at hb
        rcases hb with ⟨_, rfl⟩ | ⟨x, hx, rfl⟩
        · omega
        · have := chain_le_last _ hc x (by simpa using hx) z (by simp); omega
      · apply Multiset.le_sup; simp
    rw [hsup]
    simp only [Multiset.card_add, Multiset.card_replicate, Multiset.coe_card, List.length_map, List.length_append,
      List.length_singleton]
    push_cast; ring

/-- `Ψ` è iniettiva sulle parole ordinate. -/
theorem psParts_inj (w w' : List ℕ) (hw : IsWord w) (hw' : IsWord w') (ho : ordered w = true)
    (ho' : ordered w' = true) (h : psParts w = psParts w') : w = w' := by
  have hc := ordered_chain w ho
  have hc' := ordered_chain w' ho'
  apply runs_inj w w' hw hw'
  obtain ⟨a, t, e⟩ := runs_cons_eq w
  obtain ⟨a', t', e'⟩ := runs_cons_eq w'
  rw [e] at hc ⊢; rw [e'] at hc' ⊢
  simp only [psParts, e, e', List.headD_cons, List.tail_cons] at h hc hc'
  have hcount : ∀ b (l : List ℕ), (Multiset.replicate b 1 + ((l.map (· + 2) : List ℕ) : Multiset ℕ)).count 1 = b := by
    intro b l
    rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.coe_count, List.count_eq_zero.mpr (by simp)]
    simp
  have ha : a = a' := by rw [← hcount a t, ← hcount a' t', h]
  subst ha
  have h2 := add_left_cancel h
  rw [Multiset.coe_eq_coe] at h2
  have hp : t.Perm t' := by
    have := h2.map (· - 2)
    simpa [List.map_map, Function.comp_def] using this
  have := hp.eq_of_pairwise' (List.isChain_iff_pairwise.mp hc) (List.isChain_iff_pairwise.mp hc')
  rw [this]

/-- La parola di una partizione: gli 1, poi le parti `j ≥ 2` in ordine crescente, ciascuna come `2 1^(j-2)`. -/
def ofRuns (a : ℕ) (t : List ℕ) : List ℕ := List.replicate a 1 ++ t.flatMap (fun x => 2 :: List.replicate x 1)

theorem runs_rep_append (a : ℕ) (X : List ℕ) : runs (List.replicate a 1 ++ X) =
    ((runs X).headD 0 + a) :: (runs X).tail := by
  induction a with
  | zero => obtain ⟨h, t, e⟩ := runs_cons_eq X; simp [e]
  | succ a ih => rw [List.replicate_succ, List.cons_append, runs_cons, ih]; simp; omega

theorem runs_flat (t : List ℕ) : runs (t.flatMap (fun x => 2 :: List.replicate x 1)) = 0 :: t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    rw [List.flatMap_cons, List.cons_append, runs_cons_two, runs_rep_append, ih]; simp

theorem runs_ofRuns (a : ℕ) (t : List ℕ) : runs (ofRuns a t) = a :: t := by
  rw [ofRuns, runs_rep_append, runs_flat]; simp

theorem ofRuns_word (a : ℕ) (t : List ℕ) : IsWord (ofRuns a t) := by
  intro x hx
  simp only [ofRuns, List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_cons] at hx
  rcases hx with ⟨_, rfl⟩ | ⟨_, _, rfl | ⟨_, rfl⟩⟩ <;> simp

/-- La parola di una partizione. -/
def toWord {n : ℕ} (π : Nat.Partition n) : List ℕ :=
  ofRuns (π.parts.count 1) ((π.parts.filter (2 ≤ ·)).sort.map (· - 2))

theorem map_sub_add : ∀ L : List ℕ, (∀ x ∈ L, 2 ≤ x) → L.map (fun x => x - 2 + 2) = L
  | [], _ => rfl
  | x :: L, h => by
    simp only [List.map_cons, map_sub_add L (fun y hy => h y (by simp [hy]))]
    have := h x (by simp); congr 1; omega

theorem psParts_toWord {n : ℕ} (π : Nat.Partition n) : psParts (toWord π) = π.parts := by
  unfold psParts toWord
  rw [runs_ofRuns]
  simp only [List.headD_cons, List.tail_cons, List.map_map, Function.comp_def]
  have e1 : ((π.parts.filter (2 ≤ ·)).sort.map (fun x => x - 2 + 2)) = (π.parts.filter (2 ≤ ·)).sort := by
    apply map_sub_add
    intro x hx
    exact (Multiset.mem_filter.mp ((Multiset.mem_sort _).mp hx)).2
  rw [e1, Multiset.sort_eq]
  have e2 : Multiset.replicate (π.parts.count 1) 1 = π.parts.filter (fun x => ¬ 2 ≤ x) := by
    rw [← Multiset.filter_eq']
    apply Multiset.filter_congr
    intro x hx; have := π.parts_pos hx; omega
  rw [e2, add_comm, Multiset.filter_add_not]

theorem toWord_word {n : ℕ} (π : Nat.Partition n) : IsWord (toWord π) := ofRuns_word _ _

theorem toWord_sum {n : ℕ} (π : Nat.Partition n) : (toWord π).sum = n := by
  rw [← psParts_sum _ (toWord_word π), psParts_toWord, π.parts_sum]

theorem toWord_ordered {n : ℕ} (π : Nat.Partition n) : ordered (toWord π) = true := by
  rw [ordered_runs, nondecr_iff, toWord, runs_ofRuns, List.tail_cons, List.isChain_iff_pairwise, List.pairwise_map]
  exact (Multiset.pairwise_sort _ _).imp (fun h => by omega)

end Crank
