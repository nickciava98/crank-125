import Crank.CA.Defs
import Crank.Main
/-!
Teorema CA, parti 2 e 3 dalla parte 1 (ramo C §11, Lemma K₀): se le celle partizionano `W_n`, `t ∣ |C|` e ogni
cella ha al più `|C|/t` ordinate, allora per ogni `σ` e ogni `i < t`
`t · (#{y ordinata : σ(y) ≡ i} + #{x ∈ E_n : s_σ(x) = i}) = |W_n|`.
-/
namespace Crank.CA
open Crank

def cw (z K : ℕ) (x : List ℕ) : List (List ℕ) := (cell z K x).map Prod.snd

/-- Le celle partizionano `W_n`, `t` divide le taglie e ogni cella ha al più `|C|/t` ordinate. -/
def Good (z K t : ℕ) : Prop := ∀ x ∈ wordsOf (z * K + z - 1),
  (x ∈ cw z K x ∧ (cw z K x).Nodup ∧ ∀ y ∈ cw z K x, y ∈ wordsOf (z * K + z - 1) ∧ cell z K y = cell z K x) ∧
    t ∣ (cell z K x).length ∧ t * nOrd (cell z K x) ≤ (cell z K x).length

theorem count_range_rep (a : ℕ → ℕ) : ∀ (t i : ℕ), i < t →
    ((List.range t).flatMap (fun j => List.replicate (a j) j)).count i = a i
  | 0, i, h => by omega
  | t + 1, i, h => by
    rw [List.range_succ, List.flatMap_append, List.count_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_replicate]
    by_cases hi : i = t
    · subst hi
      have : ((List.range i).flatMap (fun j => List.replicate (a j) j)).count i = 0 := by
        rw [List.count_eq_zero]; simp
      rw [this]; simp
    · rw [count_range_rep a t i (by omega)]
      have : (t == i) = false := by simp; omega
      simp [this]

theorem sum_range_ind : ∀ (t a : ℕ), a < t → ((List.range t).map (fun i => if a = i then 1 else 0)).sum = 1
  | 0, a, h => by omega
  | t + 1, a, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases ha : a = t
    · subst ha
      have : ((List.range a).map (fun i => if a = i then 1 else 0)).sum = 0 := by
        rw [List.sum_eq_zero]; intro x hx; simp at hx; obtain ⟨i, hi, rfl⟩ := hx; simp; omega
      simp [this]
    · rw [sum_range_ind t a (by omega)]; simp [ha]

theorem sum_count_range (t : ℕ) (l : List ℕ) (h : ∀ v ∈ l, v < t) :
    ((List.range t).map (fun i => l.count i)).sum = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ih' := ih (fun v hv => h v (by simp [hv]))
    have e : (List.range t).map (fun i => (a :: l).count i) =
        (List.range t).map (fun i => l.count i + (if a = i then 1 else 0)) := by
      apply List.map_congr_left; intro i _
      by_cases h : a = i <;> simp [List.count_cons, h]
    rw [e, List.sum_map_add, ih', sum_range_ind t a ha]; simp

theorem sum_sub (m : ℕ) (c : ℕ → ℕ) : ∀ t, (∀ i < t, c i ≤ m) →
    ((List.range t).map (fun i => m - c i)).sum + ((List.range t).map c).sum = t * m
  | 0, _ => by simp
  | t + 1, h => by
    have := sum_sub m c t (fun i hi => h i (by omega))
    have ht := h t (by omega)
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    rw [Nat.succ_mul]; omega

theorem vals_lt (t : ℕ) (ht : 0 < t) (σ : List ℕ → ℕ) (C : List (List ℕ × List ℕ)) : ∀ v ∈ vals t σ C, v < t := by
  intro v hv
  simp only [vals, List.mem_map, List.mem_filter] at hv
  obtain ⟨km, _, rfl⟩ := hv
  exact Nat.mod_lt _ ht

theorem length_vals (t : ℕ) (σ : List ℕ → ℕ) (C : List (List ℕ × List ℕ)) : (vals t σ C).length = nOrd C := by
  simp [vals, nOrd]

theorem count_le_m (t : ℕ) (ht : 0 < t) (σ : List ℕ → ℕ) (C : List (List ℕ × List ℕ))
    (hv : t * nOrd C ≤ C.length) (i : ℕ) : (vals t σ C).count i ≤ C.length / t := by
  have h1 := List.count_le_length (a := i) (l := vals t σ C)
  rw [length_vals] at h1
  have : nOrd C ≤ C.length / t := (Nat.le_div_iff_mul_le ht).mpr (by linarith)
  omega

theorem count_comp (t : ℕ) (σ : List ℕ → ℕ) (C : List (List ℕ × List ℕ)) (i : ℕ) (hi : i < t) :
    (comp t σ C).count i = C.length / t - (vals t σ C).count i :=
  count_range_rep (fun j => C.length / t - (vals t σ C).count j) t i hi

theorem length_nonOrd (C : List (List ℕ × List ℕ)) : (nonOrd C).length + nOrd C = C.length := by
  simp only [nonOrd, nOrd, List.length_map, List.length_mergeSort]
  have := List.length_eq_length_filter_add (l := C) (fun km => ordered km.2)
  omega

theorem length_comp (t : ℕ) (ht : 0 < t) (σ : List ℕ → ℕ) (C : List (List ℕ × List ℕ))
    (hv : t * nOrd C ≤ C.length) (hd : t ∣ C.length) : (comp t σ C).length = (nonOrd C).length := by
  have hs := sum_count_range t (vals t σ C) (vals_lt t ht σ C)
  rw [length_vals] at hs
  have hsub := sum_sub (C.length / t) (fun i => (vals t σ C).count i) t (fun i _ => count_le_m t ht σ C hv i)
  have hn := length_nonOrd C
  have hl : (comp t σ C).length = ((List.range t).map (fun i => C.length / t - (vals t σ C).count i)).sum := by
    simp [comp, List.length_flatMap]
  rw [hl]
  obtain ⟨m, hm⟩ := hd
  rw [hm, Nat.mul_div_cancel_left _ ht] at hsub
  rw [hm, Nat.mul_div_cancel_left _ ht]
  omega

/-- Il contributo di una parola alla classe `i`. -/
def hval (z K t : ℕ) (σ : List ℕ → ℕ) (i : ℕ) (y : List ℕ) : ℕ :=
  if ordered y then (if σ y % t = i then 1 else 0) else (if s z K t σ y = i then 1 else 0)

/-- La somma su una cella. -/
theorem cell_sum (z K t : ℕ) (ht : 0 < t) (σ : List ℕ → ℕ) (hk : Good z K t) (x : List ℕ)
    (hx : x ∈ wordsOf (z * K + z - 1)) (i : ℕ) (hi : i < t) :
    ((cw z K x).map (hval z K t σ i)).sum = (cell z K x).length / t := by
  obtain ⟨⟨_, hnd, hall⟩, hd, hv⟩ := hk x hx
  set C := cell z K x
  rw [sum_split _ ordered]
  have e1 : ((cw z K x).filter ordered).map (hval z K t σ i) =
      ((cw z K x).filter ordered).map (fun y => if σ y % t = i then 1 else 0) := by
    apply List.map_congr_left; intro y hy; simp [hval, (List.mem_filter.mp hy).2]
  have e2 : ((cw z K x).filter (fun y => !ordered y)).map (hval z K t σ i) =
      ((cw z K x).filter (fun y => !ordered y)).map
        (fun y => if (comp t σ C).getD ((nonOrd C).idxOf y) 0 = i then 1 else 0) := by
    apply List.map_congr_left; intro y hy
    have h1 := (List.mem_filter.mp hy)
    have hcy := (hall y h1.1).2
    simp only [Bool.not_eq_true'] at h1
    simp [hval, h1.2, s, hcy, C]
  have hvals : vals t σ C = ((cw z K x).filter ordered).map (fun y => σ y % t) := by
    simp [vals, cw, C, List.filter_map, List.map_map, Function.comp_def]
  have hperm : (nonOrd C).Perm ((cw z K x).filter (fun y => !ordered y)) := nonOrd_perm C
  have hnd' : (nonOrd C).Nodup := hperm.nodup_iff.mpr (hnd.filter _)
  have hm : (nonOrd C).map (fun y => if (comp t σ C).getD ((nonOrd C).idxOf y) 0 = i then 1 else 0) =
      ((nonOrd C).map (fun y => (comp t σ C).getD ((nonOrd C).idxOf y) 0)).map
        (fun v => if v = i then 1 else 0) := by
    rw [List.map_map]; rfl
  rw [e1, e2, ← (hperm.map _).sum_eq, hm, map_idx _ _ hnd' (length_comp t ht σ C hv hd)]
  have hc1 : ((((cw z K x).filter ordered).map (fun y => if σ y % t = i then 1 else 0))).sum =
      (vals t σ C).count i := by
    rw [hvals, count_eq_sum, List.map_map]; rfl
  rw [hc1, ← count_eq_sum, count_comp t σ C i hi]
  have hle := count_le_m t ht σ C hv i
  omega

/-- **Doppio conteggio**: `t · Σ_{y ∈ W} hval(y) = |W|`. -/
theorem total_sum (z K t : ℕ) (ht : 0 < t) (σ : List ℕ → ℕ) (hk : Good z K t) (i : ℕ) (hi : i < t) :
    t * ((wordsOf (z * K + z - 1)).map (hval z K t σ i)).sum = (wordsOf (z * K + z - 1)).length := by
  classical
  set n := z * K + z - 1
  set W := (wordsOf n).toFinset
  have hWn := wordsOf_nodup n
  let Cf : List ℕ → Finset (List ℕ) := fun x => (cw z K x).toFinset
  have hcard : ∀ x ∈ W, (Cf x).card = (cell z K x).length := by
    intro x hx
    have := ((hk x (List.mem_toFinset.mp hx)).1).2.1
    rw [List.card_toFinset, List.dedup_eq_self.mpr this]; simp [cw]
  have hpos : ∀ x ∈ W, 0 < (cell z K x).length := by
    intro x hx
    have := ((hk x (List.mem_toFinset.mp hx)).1).1
    have : 0 < (cw z K x).length := List.length_pos_of_mem this
    simpa [cw] using this
  have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsumC : ∀ x ∈ W, ∑ y ∈ Cf x, (hval z K t σ i y : ℚ) = ((cell z K x).length : ℚ) / t := by
    intro x hx
    have hs := cell_sum z K t ht σ hk x (List.mem_toFinset.mp hx) i hi
    have hnd := ((hk x (List.mem_toFinset.mp hx)).1).2.1
    have h5 := (hk x (List.mem_toFinset.mp hx)).2.1
    rw [List.sum_toFinset _ hnd]
    have hc := congrArg (Nat.cast : ℕ → ℚ) hs
    rw [Nat.cast_list_sum, List.map_map, Nat.cast_div h5 htq] at hc
    rw [← hc]; rfl
  have hsym : ∀ x ∈ W, ∀ y ∈ W, y ∈ Cf x → Cf y = Cf x ∧ x ∈ Cf y := by
    intro x hx y hy hxy
    have hc := (((hk x (List.mem_toFinset.mp hx)).1).2.2 y (List.mem_toFinset.mp hxy)).2
    have e : Cf y = Cf x := by simp only [Cf, cw, hc]
    exact ⟨e, by rw [e]; exact List.mem_toFinset.mpr ((hk x (List.mem_toFinset.mp hx)).1).1⟩
  have hsub : ∀ x ∈ W, Cf x ⊆ W := by
    intro x hx y hy
    exact List.mem_toFinset.mpr (((hk x (List.mem_toFinset.mp hx)).1).2.2 y (List.mem_toFinset.mp hy)).1
  have key : ∑ y ∈ W, (hval z K t σ i y : ℚ) =
      ∑ y ∈ W, ∑ x ∈ W, if y ∈ Cf x then (hval z K t σ i y : ℚ) / (Cf x).card else 0 := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [← Finset.sum_filter]
    have hf : W.filter (fun x => y ∈ Cf x) = Cf y := by
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hyx⟩; exact (hsym x hx y hy hyx).2
      · intro hxy; exact ⟨hsub y hy hxy, (hsym y hy x (hsub y hy hxy) hxy).2⟩
    rw [hf]
    have : ∀ x ∈ Cf y, (hval z K t σ i y : ℚ) / (Cf x).card = (hval z K t σ i y : ℚ) / (Cf y).card := by
      intro x hx; rw [(hsym y hy x (hsub y hy hx) hx).1]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have : ((Cf y).card : ℚ) ≠ 0 := by rw [hcard y hy]; exact_mod_cast (hpos y hy).ne'
    field_simp
  rw [Finset.sum_comm] at key
  have key2 : ∑ x ∈ W, ∑ y ∈ W, (if y ∈ Cf x then (hval z K t σ i y : ℚ) / (Cf x).card else 0) =
      ∑ x ∈ W, (1 / t : ℚ) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub x hx),
      ← Finset.sum_div, hsumC x hx, hcard x hx]
    have : ((cell z K x).length : ℚ) ≠ 0 := by exact_mod_cast (hpos x hx).ne'
    field_simp
  rw [key2, Finset.sum_const, List.card_toFinset, List.dedup_eq_self.mpr hWn, nsmul_eq_mul,
    List.sum_toFinset _ hWn] at key
  have hc : ((((wordsOf n).map (hval z K t σ i)).sum : ℕ) : ℚ) =
      ((wordsOf n).map (fun y => (hval z K t σ i y : ℚ))).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [← hc] at key
  have : (t : ℚ) * ((((wordsOf n).map (hval z K t σ i)).sum : ℕ) : ℚ) = ((wordsOf n).length : ℚ) := by
    rw [key]; field_simp
  exact_mod_cast this

/-- **Teorema CA, parte 2** (dalla parte 1): `t·(#{ordinate con σ ≡ i} + #{x ∈ E_n : s_σ(x) = i}) = |W_n|`. -/
theorem ca_part2 (z K t : ℕ) (ht : 0 < t) (σ : List ℕ → ℕ) (hk : Good z K t) (i : ℕ) (hi : i < t) :
    t * (((wordsOf (z * K + z - 1)).filter (fun w => ordered w && decide (σ w % t = i))).length +
      ((E (z * K + z - 1)).filter (fun x => s z K t σ x = i)).length) = (wordsOf (z * K + z - 1)).length := by
  have h := total_sum z K t ht σ hk i hi
  rw [sum_split _ ordered] at h
  have e1 : ((wordsOf (z * K + z - 1)).filter ordered).map (hval z K t σ i) =
      ((wordsOf (z * K + z - 1)).filter ordered).map (fun y => if decide (σ y % t = i) then 1 else 0) := by
    apply List.map_congr_left; intro y hy; simp [hval, (List.mem_filter.mp hy).2]
  have e2 : ((wordsOf (z * K + z - 1)).filter (fun y => !ordered y)).map (hval z K t σ i) =
      (E (z * K + z - 1)).map (fun y => if decide (s z K t σ y = i) then 1 else 0) := by
    unfold E
    apply List.map_congr_left; intro y hy
    have := (List.mem_filter.mp hy).2; simp only [Bool.not_eq_true'] at this
    simp [hval, this]
  rw [e1, e2, sum_ind, sum_ind, List.filter_filter] at h
  have e3 : (wordsOf (z * K + z - 1)).filter (fun w => decide (σ w % t = i) && ordered w) =
      (wordsOf (z * K + z - 1)).filter (fun w => ordered w && decide (σ w % t = i)) := by
    apply List.filter_congr; intro w _; exact Bool.and_comm _ _
  rw [e3] at h
  exact h

end Crank.CA
