import Crank.Defs
/-!
Lemma K₀, parte locale (dimostrata senza `native_decide`): in una cella valida con 5 ∣ |C|, le parole
non ordinate, accoppiate in ordine di chiave con il multinsieme complementare, danno il residuo `i`
esattamente |C|/5 − V_C(i) volte.
-/
namespace Crank

theorem count_comp (C : List (List ℕ × List ℕ)) (i : ℕ) (hi : i < 5) :
    (comp C).count i = C.length / 5 - (vals C).count i := by
  unfold comp
  rw [List.count_flatMap]
  interval_cases i <;> simp [List.range_succ, List.count_replicate]

theorem vals_lt (C : List (List ℕ × List ℕ)) : ∀ v ∈ vals C, v < 5 := by
  intro v hv
  simp only [vals, List.mem_map, List.mem_filter] at hv
  obtain ⟨km, _, rfl⟩ := hv
  omega

theorem length_vals (C : List (List ℕ × List ℕ)) :
    (vals C).length = (C.filter (fun km => ordered km.2)).length := by
  simp [vals]

theorem sum_count_range (l : List ℕ) (h : ∀ v ∈ l, v < 5) :
    ((List.range 5).map (fun i => l.count i)).sum = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have := ih (fun v hv => h v (by simp [hv]))
    simp only [List.count_cons, List.length_cons] at *
    interval_cases a <;> simp [List.range_succ] at * <;> omega

theorem length_nonOrd (C : List (List ℕ × List ℕ)) :
    (nonOrd C).length + (C.filter (fun km => ordered km.2)).length = C.length := by
  simp only [nonOrd, List.length_map, List.length_mergeSort]
  have := List.length_eq_length_filter_add (l := C) (fun km => ordered km.2)
  omega

theorem length_comp (C : List (List ℕ × List ℕ)) (hv : valid C = true) (hd : 5 ∣ C.length) :
    (comp C).length = (nonOrd C).length := by
  have hle : ∀ i < 5, (vals C).count i ≤ C.length / 5 := by
    intro i hi
    simp only [valid, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hv
    exact hv i hi
  have hs := sum_count_range (vals C) (vals_lt C)
  have hn := length_nonOrd C
  rw [length_vals] at hs
  have h0 := hle 0 (by omega); have h1 := hle 1 (by omega); have h2 := hle 2 (by omega)
  have h3 := hle 3 (by omega); have h4 := hle 4 (by omega)
  obtain ⟨m, hm⟩ := hd
  simp [comp, List.range_succ] at hs ⊢
  rw [hm] at h0 h1 h2 h3 h4 hn ⊢
  simp at h0 h1 h2 h3 h4 ⊢
  omega

theorem K0_local (C : List (List ℕ × List ℕ)) (hv : valid C = true) (hd : 5 ∣ C.length)
    (i : ℕ) (hi : i < 5) :
    (((nonOrd C).zip (comp C)).map Prod.snd).count i = C.length / 5 - (vals C).count i := by
  rw [List.map_snd_zip (by rw [length_comp C hv hd]), count_comp C i hi]

end Crank
