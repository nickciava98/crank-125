import Crank.Partition
import Crank.K0
/-!
Conteggio per celle (preprint §4.1, «Prova di 2 da 1», senza radici dell'unità): in ogni cella `C`, il numero delle
ordinate con `rk ≡ i` più quello delle non ordinate con `s = i` è `|C|/5`; sommando sulle celle,
`#{ordinate con rk ≡ i} + #{escluse con s = i} = |W_n|/5`.
-/
namespace Crank

/-- Le celle di `W_{5k+4}` partizionano `W_{5k+4}` e sono valide. -/
def Good (k : ℕ) : Prop := ∀ x ∈ wordsOf (5 * k + 4),
  (x ∈ cw k x ∧ (cw k x).Nodup ∧ ∀ y ∈ cw k x, y ∈ wordsOf (5 * k + 4) ∧ cell k y = cell k x) ∧
    valid (cell k x) = true

theorem good_of (k : ℕ) (hk : 3 ≤ k) : Good k := fun x hx => ⟨cell_struct k hk x hx, cell_valid k hk x hx⟩

/-- Il contributo di una parola alla classe `i`. -/
def hval (k i : ℕ) (y : List ℕ) : ℕ :=
  if ordered y then (if ((rk y) % 5).toNat = i then 1 else 0) else (if s k y = i then 1 else 0)

theorem members_len (k : ℕ) (w : List ℕ) : (members k w).length % 5 = 0 := by
  unfold members; split <;> simp [fills, wordsOf]

theorem cell_len (k : ℕ) (w : List ℕ) : (cell k w).length % 5 = 0 := by
  simp only [cell]; split
  · rename_i p q _
    have h1 := members_len k p; have h2 := members_len k q
    simp only [List.length_append, List.length_map]; omega
  · exact members_len k w

theorem cell_len' (k : ℕ) (w : List ℕ) : 5 ∣ (cell k w).length := by
  have := cell_len k w; omega

theorem sum_split (l : List (List ℕ)) (p : List ℕ → Bool) (h : List ℕ → ℕ) :
    (l.map h).sum = ((l.filter p).map h).sum + ((l.filter (fun y => !p y)).map h).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases hp : p a <;> simp [List.filter_cons, hp, ih] <;> ring

theorem count_eq_sum (l : List ℕ) (i : ℕ) : l.count i = (l.map (fun v => if v = i then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a = i <;> simp [List.count_cons, h, ih] <;> omega

theorem map_idx (l : List (List ℕ)) (c : List ℕ) (hl : l.Nodup) (hc : c.length = l.length) :
    l.map (fun y => c.getD (l.idxOf y) 0) = c := by
  apply List.ext_getElem (by simp [hc])
  intro j h1 h2
  simp only [List.getElem_map]
  rw [List.Nodup.idxOf_getElem hl j (by simpa using h1), List.getD_eq_getElem _ _ h2]

theorem nonOrd_perm (C : List (List ℕ × List ℕ)) :
    (nonOrd C).Perm ((C.map Prod.snd).filter (fun y => !ordered y)) := by
  unfold nonOrd
  rw [List.filter_map]
  exact (List.mergeSort_perm _ _).map _

/-- La somma su una cella. -/
theorem cell_sum (k : ℕ) (hk : Good k) (x : List ℕ) (hx : x ∈ wordsOf (5 * k + 4)) (i : ℕ) (hi : i < 5) :
    ((cw k x).map (hval k i)).sum = (cell k x).length / 5 := by
  obtain ⟨⟨_, hnd, hall⟩, hv⟩ := hk x hx
  set C := cell k x
  rw [sum_split _ ordered]
  have e1 : ((cw k x).filter ordered).map (hval k i) =
      ((cw k x).filter ordered).map (fun y => if ((rk y) % 5).toNat = i then 1 else 0) := by
    apply List.map_congr_left; intro y hy; simp [hval, (List.mem_filter.mp hy).2]
  have e2 : ((cw k x).filter (fun y => !ordered y)).map (hval k i) =
      ((cw k x).filter (fun y => !ordered y)).map
        (fun y => if (comp C).getD ((nonOrd C).idxOf y) 0 = i then 1 else 0) := by
    apply List.map_congr_left; intro y hy
    have h1 := (List.mem_filter.mp hy)
    have hcy := (hall y h1.1).2
    simp only [Bool.not_eq_true'] at h1
    simp [hval, h1.2, s, hcy, C]
  have hvals : vals C = ((cw k x).filter ordered).map (fun y => ((rk y) % 5).toNat) := by
    simp [vals, cw, C, List.filter_map, List.map_map, Function.comp_def]
  have hperm : (nonOrd C).Perm ((cw k x).filter (fun y => !ordered y)) := nonOrd_perm C
  have hnd' : (nonOrd C).Nodup := hperm.nodup_iff.mpr (hnd.filter _)
  have hm : (nonOrd C).map (fun y => if (comp C).getD ((nonOrd C).idxOf y) 0 = i then 1 else 0) =
      ((nonOrd C).map (fun y => (comp C).getD ((nonOrd C).idxOf y) 0)).map (fun v => if v = i then 1 else 0) := by
    rw [List.map_map]; rfl
  rw [e1, e2, ← (hperm.map _).sum_eq, hm, map_idx _ _ hnd' (length_comp C hv (cell_len' k x))]
  have hc1 : ((((cw k x).filter ordered).map (fun y => if ((rk y) % 5).toNat = i then 1 else 0))).sum =
      (vals C).count i := by
    rw [hvals, count_eq_sum, List.map_map]; rfl
  rw [hc1, ← count_eq_sum, count_comp C i hi]
  have hle : (vals C).count i ≤ C.length / 5 := by
    simp only [valid, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hv
    exact hv i hi
  omega

theorem wordsOf_nodup : ∀ n, (wordsOf n).Nodup
  | 0 => by simp [wordsOf]
  | 1 => by simp [wordsOf]
  | n + 2 => by
    simp only [wordsOf]
    refine List.Nodup.append ((wordsOf_nodup (n + 1)).map (fun a b h => by simpa using h))
      ((wordsOf_nodup n).map (fun a b h => by simpa using h)) ?_
    intro y h1 h2
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨b, _, e⟩ := List.mem_map.mp h2
    simp at e

/-- **Doppio conteggio**: `5 · Σ_{y ∈ W} hval(y) = |W|`. -/
theorem total_sum (k : ℕ) (hk : Good k) (i : ℕ) (hi : i < 5) :
    5 * ((wordsOf (5 * k + 4)).map (hval k i)).sum = (wordsOf (5 * k + 4)).length := by
  classical
  set n := 5 * k + 4
  set W := (wordsOf n).toFinset
  have hWn := wordsOf_nodup n
  let Cf : List ℕ → Finset (List ℕ) := fun x => (cw k x).toFinset
  have hcard : ∀ x ∈ W, (Cf x).card = (cell k x).length := by
    intro x hx
    have := ((hk x (List.mem_toFinset.mp hx)).1).2.1
    rw [List.card_toFinset, List.dedup_eq_self.mpr this]; simp [cw]
  have hpos : ∀ x ∈ W, 0 < (cell k x).length := by
    intro x hx
    have := ((hk x (List.mem_toFinset.mp hx)).1).1
    have : 0 < (cw k x).length := List.length_pos_of_mem this
    simpa [cw] using this
  have hsumC : ∀ x ∈ W, ∑ y ∈ Cf x, (hval k i y : ℚ) = ((cell k x).length : ℚ) / 5 := by
    intro x hx
    have hs := cell_sum k hk x (List.mem_toFinset.mp hx) i hi
    have hnd := ((hk x (List.mem_toFinset.mp hx)).1).2.1
    have h5 := cell_len' k x
    rw [List.sum_toFinset _ hnd]
    have hc := congrArg (Nat.cast : ℕ → ℚ) hs
    rw [Nat.cast_list_sum, List.map_map, Nat.cast_div h5 (by norm_num)] at hc
    rw [Nat.cast_ofNat] at hc
    rw [← hc]; rfl
  -- simmetria
  have hsym : ∀ x ∈ W, ∀ y ∈ W, y ∈ Cf x → Cf y = Cf x ∧ x ∈ Cf y := by
    intro x hx y hy hxy
    have hc := (((hk x (List.mem_toFinset.mp hx)).1).2.2 y (List.mem_toFinset.mp hxy)).2
    have e : Cf y = Cf x := by simp only [Cf, cw, hc]
    exact ⟨e, by rw [e]; exact List.mem_toFinset.mpr ((hk x (List.mem_toFinset.mp hx)).1).1⟩
  have hsub : ∀ x ∈ W, Cf x ⊆ W := by
    intro x hx y hy
    exact List.mem_toFinset.mpr (((hk x (List.mem_toFinset.mp hx)).1).2.2 y (List.mem_toFinset.mp hy)).1
  have key : ∑ y ∈ W, (hval k i y : ℚ) =
      ∑ y ∈ W, ∑ x ∈ W, if y ∈ Cf x then (hval k i y : ℚ) / (Cf x).card else 0 := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [← Finset.sum_filter]
    have hf : W.filter (fun x => y ∈ Cf x) = Cf y := by
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hyx⟩; exact (hsym x hx y hy hyx).2
      · intro hxy; exact ⟨hsub y hy hxy, (hsym y hy x (hsub y hy hxy) hxy).2⟩
    rw [hf]
    have : ∀ x ∈ Cf y, (hval k i y : ℚ) / (Cf x).card = (hval k i y : ℚ) / (Cf y).card := by
      intro x hx; rw [(hsym y hy x (hsub y hy hx) hx).1]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have : ((Cf y).card : ℚ) ≠ 0 := by rw [hcard y hy]; exact_mod_cast (hpos y hy).ne'
    field_simp
  rw [Finset.sum_comm] at key
  have key2 : ∑ x ∈ W, ∑ y ∈ W, (if y ∈ Cf x then (hval k i y : ℚ) / (Cf x).card else 0) =
      ∑ x ∈ W, (1 / 5 : ℚ) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub x hx),
      ← Finset.sum_div, hsumC x hx, hcard x hx]
    have : ((cell k x).length : ℚ) ≠ 0 := by exact_mod_cast (hpos x hx).ne'
    field_simp
  rw [key2, Finset.sum_const, List.card_toFinset, List.dedup_eq_self.mpr hWn, nsmul_eq_mul,
    List.sum_toFinset _ hWn] at key
  have hc : ((((wordsOf n).map (hval k i)).sum : ℕ) : ℚ) = ((wordsOf n).map (fun y => (hval k i y : ℚ))).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [← hc] at key
  have : (5 : ℚ) * ((((wordsOf n).map (hval k i)).sum : ℕ) : ℚ) = ((wordsOf n).length : ℚ) := by
    rw [key]; ring
  exact_mod_cast this

end Crank
