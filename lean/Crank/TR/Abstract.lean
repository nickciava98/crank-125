import Crank.CA.Count
/-!
**Teorema TR (A)**, forma universale (ramo T §1.4): un sistema di celle modulo `T` su un insieme finito di parole
`W`, un sottoinsieme `A` (un predicato) e una statistica `v` su `A`. Se in ogni cella ogni residuo compare al più
`|C|/T` volte fra i valori di `v` sui membri in `A`, il completamento `sA` sui membri fuori da `A` ha
`#{y ∈ A : v y ≡ i} + #{x ∉ A : sA x = i} = |W|/T`. Con `A` = ordinate è l'andata (CC, CA), con `A` = non ordinate
il ritorno; il completamento del completamento ridà, cella per cella, il multinsieme di partenza.
-/
namespace Crank.TR
open Crank Crank.CA

/-- I valori di `v` (ridotti mod `T`) sui membri della cella che stanno in `A`. -/
def valsA (T : ℕ) (A : List ℕ → Bool) (v : List ℕ → ℕ) (C : List (List ℕ × List ℕ)) : List ℕ :=
  (C.filter (fun km => A km.2)).map (fun km => v km.2 % T)

/-- Il multinsieme complementare, in ordine crescente. -/
def compA (T : ℕ) (A : List ℕ → Bool) (v : List ℕ → ℕ) (C : List (List ℕ × List ℕ)) : List ℕ :=
  (List.range T).flatMap (fun i => List.replicate (C.length / T - (valsA T A v C).count i) i)

/-- I membri fuori da `A`, in ordine crescente di chiave. -/
def restA (A : List ℕ → Bool) (C : List (List ℕ × List ℕ)) : List (List ℕ) :=
  ((C.filter (fun km => !A km.2)).mergeSort (fun a b => keyLe a.1 b.1)).map (·.2)

/-- Il completamento: il membro `x ∉ A` riceve il valore di `compA` al suo posto in `restA`. -/
def sA (cellOf : List ℕ → List (List ℕ × List ℕ)) (T : ℕ) (A : List ℕ → Bool) (v : List ℕ → ℕ)
    (x : List ℕ) : ℕ :=
  (compA T A v (cellOf x)).getD ((restA A (cellOf x)).idxOf x) 0

/-- Sistema di celle modulo `T` su `W`: ogni parola sta nella sua cella, le celle non hanno ripetizioni, sono chiuse
e hanno taglia multipla di `T`. -/
structure Cells (W : List (List ℕ)) (cellOf : List ℕ → List (List ℕ × List ℕ)) (T : ℕ) : Prop where
  self : ∀ x ∈ W, x ∈ (cellOf x).map Prod.snd
  nodup : ∀ x ∈ W, ((cellOf x).map Prod.snd).Nodup
  closed : ∀ x ∈ W, ∀ y ∈ (cellOf x).map Prod.snd, y ∈ W ∧ cellOf y = cellOf x
  dvd : ∀ x ∈ W, T ∣ (cellOf x).length

/-- Validità: in ogni cella ogni residuo compare al più `|C|/T` volte fra i valori su `A`. -/
def ValidA (W : List (List ℕ)) (cellOf : List ℕ → List (List ℕ × List ℕ)) (T : ℕ) (A : List ℕ → Bool)
    (v : List ℕ → ℕ) : Prop :=
  ∀ x ∈ W, ∀ i < T, T * (valsA T A v (cellOf x)).count i ≤ (cellOf x).length

theorem valsA_lt (T : ℕ) (hT : 0 < T) (A : List ℕ → Bool) (v : List ℕ → ℕ) (C : List (List ℕ × List ℕ)) :
    ∀ u ∈ valsA T A v C, u < T := by
  intro u hu
  simp only [valsA, List.mem_map, List.mem_filter] at hu
  obtain ⟨km, _, rfl⟩ := hu
  exact Nat.mod_lt _ hT

theorem length_valsA (T : ℕ) (A : List ℕ → Bool) (v : List ℕ → ℕ) (C : List (List ℕ × List ℕ)) :
    (valsA T A v C).length = (C.filter (fun km => A km.2)).length := by
  simp [valsA]

theorem count_compA (T : ℕ) (A : List ℕ → Bool) (v : List ℕ → ℕ) (C : List (List ℕ × List ℕ)) (i : ℕ)
    (hi : i < T) : (compA T A v C).count i = C.length / T - (valsA T A v C).count i :=
  Crank.CA.count_range_rep (fun j => C.length / T - (valsA T A v C).count j) T i hi

theorem restA_perm (A : List ℕ → Bool) (C : List (List ℕ × List ℕ)) :
    (restA A C).Perm ((C.map Prod.snd).filter (fun y => !A y)) := by
  unfold restA
  rw [List.filter_map]
  exact (List.mergeSort_perm _ _).map _

theorem length_restA (A : List ℕ → Bool) (C : List (List ℕ × List ℕ)) :
    (restA A C).length + (C.filter (fun km => A km.2)).length = C.length := by
  simp only [restA, List.length_map, List.length_mergeSort]
  have := List.length_eq_length_filter_add (l := C) (fun km => A km.2)
  omega

theorem count_le (T : ℕ) (hT : 0 < T) (A : List ℕ → Bool) (v : List ℕ → ℕ) (C : List (List ℕ × List ℕ))
    (i : ℕ) (h : T * (valsA T A v C).count i ≤ C.length) : (valsA T A v C).count i ≤ C.length / T :=
  (Nat.le_div_iff_mul_le hT).mpr (by linarith)

theorem length_compA (T : ℕ) (hT : 0 < T) (A : List ℕ → Bool) (v : List ℕ → ℕ) (C : List (List ℕ × List ℕ))
    (hv : ∀ i < T, T * (valsA T A v C).count i ≤ C.length) (hd : T ∣ C.length) :
    (compA T A v C).length = (restA A C).length := by
  have hs := Crank.CA.sum_count_range T (valsA T A v C) (valsA_lt T hT A v C)
  rw [length_valsA] at hs
  have hsub := Crank.CA.sum_sub (C.length / T) (fun i => (valsA T A v C).count i) T
    (fun i hi => count_le T hT A v C i (hv i hi))
  have hn := length_restA A C
  have hl : (compA T A v C).length = ((List.range T).map (fun i => C.length / T - (valsA T A v C).count i)).sum := by
    simp [compA, List.length_flatMap]
  rw [hl]
  obtain ⟨m, hm⟩ := hd
  rw [hm, Nat.mul_div_cancel_left _ hT] at hsub
  rw [hm, Nat.mul_div_cancel_left _ hT]
  rw [hm] at hn
  omega

/-- Il contributo di una parola alla classe `i`. -/
def hvalA (cellOf : List ℕ → List (List ℕ × List ℕ)) (T : ℕ) (A : List ℕ → Bool) (v : List ℕ → ℕ) (i : ℕ)
    (y : List ℕ) : ℕ :=
  if A y then (if v y % T = i then 1 else 0) else (if sA cellOf T A v y = i then 1 else 0)

/-- I valori del completamento sui membri fuori da `A`, nell'ordine di `restA`, sono `compA`. -/
theorem map_sA (cellOf : List ℕ → List (List ℕ × List ℕ)) (T : ℕ) (hT : 0 < T) (A : List ℕ → Bool)
    (v : List ℕ → ℕ) (W : List (List ℕ)) (hc : Cells W cellOf T) (hv : ValidA W cellOf T A v) (x : List ℕ)
    (hx : x ∈ W) : (restA A (cellOf x)).map (sA cellOf T A v) = compA T A v (cellOf x) := by
  have hperm := restA_perm A (cellOf x)
  have hnd : (restA A (cellOf x)).Nodup := hperm.nodup_iff.mpr ((hc.nodup x hx).filter _)
  have e : (restA A (cellOf x)).map (sA cellOf T A v) =
      (restA A (cellOf x)).map (fun y => (compA T A v (cellOf x)).getD ((restA A (cellOf x)).idxOf y) 0) := by
    apply List.map_congr_left
    intro y hy
    have hy' : y ∈ (cellOf x).map Prod.snd := (List.mem_filter.mp (hperm.subset hy)).1
    have hcy := (hc.closed x hx y hy').2
    simp only [sA, hcy]
  rw [e, map_idx _ _ hnd (length_compA T hT A v (cellOf x) (hv x hx) (hc.dvd x hx))]

/-- La somma su una cella vale `|C|/T`. -/
theorem cell_sumA (cellOf : List ℕ → List (List ℕ × List ℕ)) (T : ℕ) (hT : 0 < T) (A : List ℕ → Bool)
    (v : List ℕ → ℕ) (W : List (List ℕ)) (hc : Cells W cellOf T) (hv : ValidA W cellOf T A v) (x : List ℕ)
    (hx : x ∈ W) (i : ℕ) (hi : i < T) :
    (((cellOf x).map Prod.snd).map (hvalA cellOf T A v i)).sum = (cellOf x).length / T := by
  set C := cellOf x
  rw [sum_split _ A]
  have e1 : ((C.map Prod.snd).filter A).map (hvalA cellOf T A v i) =
      ((C.map Prod.snd).filter A).map (fun y => if v y % T = i then 1 else 0) := by
    apply List.map_congr_left; intro y hy; simp [hvalA, (List.mem_filter.mp hy).2]
  have e2 : ((C.map Prod.snd).filter (fun y => !A y)).map (hvalA cellOf T A v i) =
      ((C.map Prod.snd).filter (fun y => !A y)).map (fun y => if sA cellOf T A v y = i then 1 else 0) := by
    apply List.map_congr_left; intro y hy
    have h1 := (List.mem_filter.mp hy).2
    simp only [Bool.not_eq_true'] at h1
    simp [hvalA, h1]
  have hvals : valsA T A v C = ((C.map Prod.snd).filter A).map (fun y => v y % T) := by
    simp [valsA, List.filter_map, List.map_map, Function.comp_def]
  have hperm := restA_perm A C
  rw [e1, e2, ← (hperm.map _).sum_eq]
  have hm : (restA A C).map (fun y => if sA cellOf T A v y = i then 1 else 0) =
      ((restA A C).map (sA cellOf T A v)).map (fun u => if u = i then 1 else 0) := by
    rw [List.map_map]; rfl
  rw [hm, map_sA cellOf T hT A v W hc hv x hx]
  have hc1 : (((C.map Prod.snd).filter A).map (fun y => if v y % T = i then 1 else 0)).sum =
      (valsA T A v C).count i := by
    rw [hvals, count_eq_sum, List.map_map]; rfl
  rw [hc1, ← count_eq_sum, count_compA T A v C i hi]
  have hle := count_le T hT A v C i (hv x hx i hi)
  omega

/-- **Doppio conteggio**: `T · Σ_{y ∈ W} hvalA(y) = |W|`. -/
theorem total_sumA (cellOf : List ℕ → List (List ℕ × List ℕ)) (T : ℕ) (hT : 0 < T) (A : List ℕ → Bool)
    (v : List ℕ → ℕ) (W : List (List ℕ)) (hWn : W.Nodup) (hc : Cells W cellOf T) (hv : ValidA W cellOf T A v)
    (i : ℕ) (hi : i < T) : T * (W.map (hvalA cellOf T A v i)).sum = W.length := by
  classical
  set Wf := W.toFinset
  let Cf : List ℕ → Finset (List ℕ) := fun x => ((cellOf x).map Prod.snd).toFinset
  have hcard : ∀ x ∈ Wf, (Cf x).card = (cellOf x).length := by
    intro x hx
    have := hc.nodup x (List.mem_toFinset.mp hx)
    rw [List.card_toFinset, List.dedup_eq_self.mpr this]; simp
  have hpos : ∀ x ∈ Wf, 0 < (cellOf x).length := by
    intro x hx
    have := List.length_pos_of_mem (hc.self x (List.mem_toFinset.mp hx))
    simpa using this
  have htq : (T : ℚ) ≠ 0 := by exact_mod_cast hT.ne'
  have hsumC : ∀ x ∈ Wf, ∑ y ∈ Cf x, (hvalA cellOf T A v i y : ℚ) = ((cellOf x).length : ℚ) / T := by
    intro x hx
    have hs := cell_sumA cellOf T hT A v W hc hv x (List.mem_toFinset.mp hx) i hi
    have hnd := hc.nodup x (List.mem_toFinset.mp hx)
    have h5 := hc.dvd x (List.mem_toFinset.mp hx)
    rw [List.sum_toFinset _ hnd]
    have hcq := congrArg (Nat.cast : ℕ → ℚ) hs
    rw [Nat.cast_list_sum, List.map_map, Nat.cast_div h5 htq] at hcq
    rw [← hcq]; rfl
  have hsym : ∀ x ∈ Wf, ∀ y ∈ Wf, y ∈ Cf x → Cf y = Cf x ∧ x ∈ Cf y := by
    intro x hx y hy hxy
    have hcc := (hc.closed x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hxy)).2
    have e : Cf y = Cf x := by simp only [Cf, hcc]
    exact ⟨e, by rw [e]; exact List.mem_toFinset.mpr (hc.self x (List.mem_toFinset.mp hx))⟩
  have hsub : ∀ x ∈ Wf, Cf x ⊆ Wf := by
    intro x hx y hy
    exact List.mem_toFinset.mpr (hc.closed x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)).1
  have key : ∑ y ∈ Wf, (hvalA cellOf T A v i y : ℚ) =
      ∑ y ∈ Wf, ∑ x ∈ Wf, if y ∈ Cf x then (hvalA cellOf T A v i y : ℚ) / (Cf x).card else 0 := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [← Finset.sum_filter]
    have hf : Wf.filter (fun x => y ∈ Cf x) = Cf y := by
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hyx⟩; exact (hsym x hx y hy hyx).2
      · intro hxy; exact ⟨hsub y hy hxy, (hsym y hy x (hsub y hy hxy) hxy).2⟩
    rw [hf]
    have : ∀ x ∈ Cf y, (hvalA cellOf T A v i y : ℚ) / (Cf x).card = (hvalA cellOf T A v i y : ℚ) / (Cf y).card := by
      intro x hx; rw [(hsym y hy x (hsub y hy hx) hx).1]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have : ((Cf y).card : ℚ) ≠ 0 := by rw [hcard y hy]; exact_mod_cast (hpos y hy).ne'
    field_simp
  rw [Finset.sum_comm] at key
  have key2 : ∑ x ∈ Wf, ∑ y ∈ Wf, (if y ∈ Cf x then (hvalA cellOf T A v i y : ℚ) / (Cf x).card else 0) =
      ∑ x ∈ Wf, (1 / T : ℚ) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub x hx),
      ← Finset.sum_div, hsumC x hx, hcard x hx]
    have : ((cellOf x).length : ℚ) ≠ 0 := by exact_mod_cast (hpos x hx).ne'
    field_simp
  rw [key2, Finset.sum_const, List.card_toFinset, List.dedup_eq_self.mpr hWn, nsmul_eq_mul,
    List.sum_toFinset _ hWn] at key
  have hcq : (((W.map (hvalA cellOf T A v i)).sum : ℕ) : ℚ) = (W.map (fun y => (hvalA cellOf T A v i y : ℚ))).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [← hcq] at key
  have : (T : ℚ) * (((W.map (hvalA cellOf T A v i)).sum : ℕ) : ℚ) = (W.length : ℚ) := by
    rw [key]; field_simp
  exact_mod_cast this

/-- **Teorema TR (A)**: `T · (#{y ∈ A : v y ≡ i} + #{x ∉ A : sA x = i}) = |W|`. -/
theorem transfer (cellOf : List ℕ → List (List ℕ × List ℕ)) (T : ℕ) (hT : 0 < T) (A : List ℕ → Bool)
    (v : List ℕ → ℕ) (W : List (List ℕ)) (hWn : W.Nodup) (hc : Cells W cellOf T) (hv : ValidA W cellOf T A v)
    (i : ℕ) (hi : i < T) :
    T * ((W.filter (fun y => A y && decide (v y % T = i))).length +
      (W.filter (fun x => !A x && decide (sA cellOf T A v x = i))).length) = W.length := by
  have h := total_sumA cellOf T hT A v W hWn hc hv i hi
  rw [sum_split _ A] at h
  have e1 : (W.filter A).map (hvalA cellOf T A v i) =
      (W.filter A).map (fun y => if decide (v y % T = i) then 1 else 0) := by
    apply List.map_congr_left; intro y hy; simp [hvalA, (List.mem_filter.mp hy).2]
  have e2 : (W.filter (fun y => !A y)).map (hvalA cellOf T A v i) =
      (W.filter (fun y => !A y)).map (fun y => if decide (sA cellOf T A v y = i) then 1 else 0) := by
    apply List.map_congr_left; intro y hy
    have := (List.mem_filter.mp hy).2; simp only [Bool.not_eq_true'] at this
    simp [hvalA, this]
  rw [e1, e2, sum_ind, sum_ind, List.filter_filter, List.filter_filter] at h
  have e3 : W.filter (fun w => decide (v w % T = i) && A w) = W.filter (fun w => A w && decide (v w % T = i)) := by
    apply List.filter_congr; intro w _; exact Bool.and_comm _ _
  have e4 : W.filter (fun w => decide (sA cellOf T A v w = i) && !A w) =
      W.filter (fun w => !A w && decide (sA cellOf T A v w = i)) := by
    apply List.filter_congr; intro w _; exact Bool.and_comm _ _
  rw [e3, e4] at h
  exact h

/-! ### Il ritorno: il completamento è valido per il complemento, e il doppio completamento ridà i multinsiemi -/

/-- Fra i membri fuori da `A`, il valore `i` del completamento compare `|C|/T − #{y ∈ A : v y ≡ i}` volte. -/
theorem count_sA (cellOf : List ℕ → List (List ℕ × List ℕ)) (T : ℕ) (hT : 0 < T) (A : List ℕ → Bool)
    (v : List ℕ → ℕ) (W : List (List ℕ)) (hc : Cells W cellOf T) (hv : ValidA W cellOf T A v) (x : List ℕ)
    (hx : x ∈ W) (i : ℕ) (hi : i < T) :
    (valsA T (fun y => !A y) (sA cellOf T A v) (cellOf x)).count i =
      (cellOf x).length / T - (valsA T A v (cellOf x)).count i := by
  have hlt : ∀ y, sA cellOf T A v y % T = sA cellOf T A v y := by
    intro y
    apply Nat.mod_eq_of_lt
    unfold sA
    rcases Nat.lt_or_ge ((restA A (cellOf y)).idxOf y) (compA T A v (cellOf y)).length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      have hm := List.getElem_mem h
      simp only [compA, List.mem_flatMap, List.mem_range, List.mem_replicate] at hm
      obtain ⟨j, hj, _, rfl⟩ := hm; exact hj
    · rw [List.getD_eq_default _ _ h]; exact hT
  have e : valsA T (fun y => !A y) (sA cellOf T A v) (cellOf x) =
      (((cellOf x).map Prod.snd).filter (fun y => !A y)).map (sA cellOf T A v) := by
    simp only [valsA, hlt, List.filter_map, List.map_map, Function.comp_def]
  rw [e, ← ((restA_perm A (cellOf x)).map (sA cellOf T A v)).count_eq, map_sA cellOf T hT A v W hc hv x hx,
    count_compA T A v _ i hi]

/-- Il completamento è valido per il complemento di `A`: ogni residuo compare al più `|C|/T` volte. -/
theorem valid_sA (cellOf : List ℕ → List (List ℕ × List ℕ)) (T : ℕ) (hT : 0 < T) (A : List ℕ → Bool)
    (v : List ℕ → ℕ) (W : List (List ℕ)) (hc : Cells W cellOf T) (hv : ValidA W cellOf T A v) :
    ValidA W cellOf T (fun y => !A y) (sA cellOf T A v) := by
  intro x hx i hi
  rw [count_sA cellOf T hT A v W hc hv x hx i hi]
  have h1 : T * ((cellOf x).length / T) ≤ (cellOf x).length := Nat.mul_div_le _ _
  have h2 : T * ((cellOf x).length / T - (valsA T A v (cellOf x)).count i) ≤ T * ((cellOf x).length / T) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

/-- **Ritorno**: completando il completamento si ritrova, in ogni cella, il multinsieme dei valori di `v` su `A`. -/
theorem roundtrip (cellOf : List ℕ → List (List ℕ × List ℕ)) (T : ℕ) (hT : 0 < T) (A : List ℕ → Bool)
    (v : List ℕ → ℕ) (W : List (List ℕ)) (hc : Cells W cellOf T) (hv : ValidA W cellOf T A v) (x : List ℕ)
    (hx : x ∈ W) (i : ℕ) (hi : i < T) :
    (valsA T A (sA cellOf T (fun y => !A y) (sA cellOf T A v)) (cellOf x)).count i =
      (valsA T A v (cellOf x)).count i := by
  have hv' := valid_sA cellOf T hT A v W hc hv
  have h := count_sA cellOf T hT (fun y => !A y) (sA cellOf T A v) W hc hv' x hx i hi
  simp only [Bool.not_not] at h
  have hA : (fun y => A y) = A := rfl
  rw [hA] at h
  rw [h, count_sA cellOf T hT A v W hc hv x hx i hi]
  have hle := count_le T hT A v (cellOf x) i (hv x hx i hi)
  omega

end Crank.TR
