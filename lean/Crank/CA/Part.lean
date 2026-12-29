import Crank.CA.Shape
import Crank.CA.Count
/-!
Le celle di CA partizionano `W_{zK+z−1}` (Lemmi B e S del ramo C §11): ogni parola si scrive `asm gs xs tl` con i
pezzi `xs`; rifare i pezzi non tocca i tagli `≡ 0, z−1 (mod z)`, quindi né `F(w)` né i pezzi né la cella.
-/
namespace Crank.CA
open Crank

theorem subst_asm_indep : ∀ (off : ℕ) (gs xs ys : List (List ℕ)) (tl : List ℕ), Ws gs → Ws xs → Ws ys →
    xs.map List.sum = ys.map List.sum →
    subst off (asm gs xs tl) (posOf off gs (xs.map List.sum)) = subst off (asm gs ys tl) (posOf off gs (ys.map List.sum))
  | off, a :: gs, x :: xs, y :: ys, tl, h1, h2, h3, hs => by
    have ha := h1 a (by simp)
    have hx := h2 x (by simp)
    have hy := h3 y (by simp)
    simp only [List.map_cons, List.cons.injEq] at hs
    have ih := subst_asm_indep (off + a.sum + x.sum) gs xs ys tl (fun v hv => h1 v (by simp [hv]))
      (fun v hv => h2 v (by simp [hv])) (fun v hv => h3 v (by simp [hv])) hs.2
    have e1 : ∀ v rest : List ℕ, takeSum a.sum (a ++ v ++ rest) = (a, v ++ rest) := by
      intro v rest; rw [List.append_assoc]; exact takeSum_exact a _ (isWord_pos ha)
    have e2x : takeSum x.sum (x ++ asm gs xs tl) = (x, asm gs xs tl) := takeSum_exact x _ (isWord_pos hx)
    have e2y : takeSum x.sum (y ++ asm gs ys tl) = (y, asm gs ys tl) := by
      rw [hs.1]; exact takeSum_exact y _ (isWord_pos hy)
    simp only [asm, List.map_cons, posOf, subst, Nat.add_sub_cancel_left]
    rw [← hs.1]
    simp only [e1, e2x, e2y]
    rw [hs.1] at ih
    rw [← hs.1] at ih
    rw [ih]
  | _, [], _, _, _, _, _, _, _ => by simp [asm, posOf]
  | _, _ :: _, [], [], _, _, _, _, _ => by simp [asm, posOf]
  | _, _ :: _, [], _ :: _, _, _, _, _, hs => by simp at hs
  | _, _ :: _, _ :: _, [], _, _, _, _, hs => by simp at hs

/-- Nessun taglio `zj` o `zj + z − 1` sta dentro un pezzo. -/
theorem pieces_out (z K : ℕ) (hz : 2 ≤ z) (w : List ℕ) : ∀ cs ∈ pieces z K w, ∀ j,
    (z * j ≤ cs.1 ∨ cs.1 + cs.2 ≤ z * j) ∧ (z * j + (z - 1) ≤ cs.1 ∨ cs.1 + cs.2 ≤ z * j + (z - 1)) := by
  have key : ∀ cs : ℕ × ℕ, (∃ a, cs = (z * a, z - 1) ∨ cs = (z * a, z - 2) ∨ cs = (z * a + 1, z - 2)) → ∀ j,
      (z * j ≤ cs.1 ∨ cs.1 + cs.2 ≤ z * j) ∧ (z * j + (z - 1) ≤ cs.1 ∨ cs.1 + cs.2 ≤ z * j + (z - 1)) := by
    rintro cs ⟨a, h⟩ j
    rcases lt_trichotomy j a with hj | rfl | hj
    · have := mul_le_of_lt z j a hj
      rcases h with rfl | rfl | rfl <;> simp only <;> omega
    · rcases h with rfl | rfl | rfl <;> simp only <;> omega
    · have := mul_le_of_lt z a j hj
      rcases h with rfl | rfl | rfl <;> simp only <;> omega
  intro cs hcs
  apply key
  unfold pieces at hcs
  split at hcs
  · rename_i L R _ _
    split at hcs
    · simp only [pieces1, List.mem_append] at hcs
      rcases hcs with ((h | h) | h) | h
      · split at h
        · simp at h; exact ⟨L - 1, Or.inr (Or.inl h)⟩
        · simp at h
      · simp at h; exact ⟨L, Or.inl h⟩
      · split at h
        · simp at h; exact ⟨L + 1, Or.inr (Or.inr h)⟩
        · simp at h
      · split at h
        · simp at h; exact ⟨L + 2, Or.inr (Or.inr h)⟩
        · simp at h
    · rcases List.mem_cons.mp hcs with h | h
      · exact ⟨L, Or.inl h⟩
      · exact ⟨R, Or.inl (List.mem_singleton.mp h)⟩
  · exact absurd hcs List.not_mem_nil

theorem free_congr (z K : ℕ) (v w : List ℕ)
    (h : ∀ j, (isCut (z * j) v ↔ isCut (z * j) w) ∧ (isCut (z * j + (z - 1)) v ↔ isCut (z * j + (z - 1)) w)) :
    free z K v = free z K w := by
  unfold free
  apply List.filter_congr
  intro j _
  apply decide_eq_decide.mpr
  rw [mem_cuts, mem_cuts, mem_cuts, mem_cuts, (h j).1, (h j).2]

theorem pieces_congr (z K : ℕ) (v w : List ℕ) (h : free z K v = free z K w) : pieces z K v = pieces z K w := by
  unfold pieces; rw [h]

theorem tuples_length : ∀ ss : List ℕ, (tuples ss).length = (ss.map (fun s => (wordsOf s).length)).prod
  | [] => rfl
  | s :: ss => by
    simp only [tuples, List.length_flatMap, List.length_map, tuples_length ss, List.map_cons, List.prod_cons,
      List.map_const', List.sum_replicate, smul_eq_mul]

/-- `x` scritta come `asm gs xs tl`, con i pezzi di `x` sugli `xs`. -/
def IsAsm (z K : ℕ) (x : List ℕ) (gs xs : List (List ℕ)) (tl : List ℕ) : Prop :=
  x = asm gs xs tl ∧ Ws gs ∧ Ws xs ∧ IsWord tl ∧ gs.length = xs.length ∧
    pieces z K x = posOf 0 gs (xs.map List.sum) ∧ z - 1 ∈ xs.map List.sum

theorem cw_asm (z K : ℕ) (gs xs : List (List ℕ)) (tl : List ℕ) (d : IsAsm z K (asm gs xs tl) gs xs tl) :
    cw z K (asm gs xs tl) = (tuples (xs.map List.sum)).map (fun fs => asm gs fs tl) := by
  obtain ⟨_, hgs, hxs, _, hl, hpc, _⟩ := d
  unfold cw cell
  rw [subst_snd, hpc]
  exact substW_asm 0 gs xs tl hgs hxs hl

/-- La parte strutturale di `Good`. -/
theorem struct_of (z K t : ℕ) (hz : 2 ≤ z) (ht : t ∣ (wordsOf (z - 1)).length) (x : List ℕ)
    (hxW : x ∈ wordsOf (z * K + z - 1)) (gs xs : List (List ℕ)) (tl : List ℕ) (d : IsAsm z K x gs xs tl) :
    (x ∈ cw z K x ∧ (cw z K x).Nodup ∧ ∀ y ∈ cw z K x, y ∈ wordsOf (z * K + z - 1) ∧ cell z K y = cell z K x) ∧
      t ∣ (cell z K x).length := by
  have hd := d
  obtain ⟨hx, hgs, hxs, htl, hl, hpc, hblk⟩ := d
  subst hx
  have hcw := cw_asm z K gs xs tl hd
  set ss := xs.map List.sum
  have hlen : gs.length = ss.length := by simp [ss, hl]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hcw]; exact List.mem_map.mpr ⟨xs, (mem_tuples ss xs).mpr ⟨hxs, rfl⟩, rfl⟩
  · rw [hcw]; exact asm_nodup gs ss tl hlen
  · intro y hy
    rw [hcw] at hy
    obtain ⟨fs, hfs, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hfw, hfss⟩ := (mem_tuples ss fs).mp hfs
    have hxw := (mem_wordsOf _ _).mp hxW
    have hyw : IsWord (asm gs fs tl) := asm_word gs fs tl hgs hfw htl
    have hys : (asm gs fs tl).sum = (asm gs xs tl).sum := asm_sum gs fs xs tl hfss
    refine ⟨(mem_wordsOf _ _).mpr ⟨hyw, by rw [hys]; exact hxw.2⟩, ?_⟩
    have hout := pieces_out z K hz (asm gs xs tl)
    rw [hpc] at hout
    have hfree : free z K (asm gs fs tl) = free z K (asm gs xs tl) := by
      apply free_congr
      intro j
      constructor
      · apply isCut_asm 0 gs fs xs tl _ hfss hgs hfw hxs
        intro cs hcs; have := (hout cs hcs j).1; simpa using this
      · apply isCut_asm 0 gs fs xs tl _ hfss hgs hfw hxs
        intro cs hcs; have := (hout cs hcs j).2; simpa using this
    unfold cell
    rw [pieces_congr z K _ _ hfree, hpc]
    have := subst_asm_indep 0 gs xs fs tl hgs hxs hfw hfss.symm
    rw [this, hfss]
  · have : (cell z K (asm gs xs tl)).length = (cw z K (asm gs xs tl)).length := by simp [cw]
    rw [this, hcw, List.length_map, tuples_length]
    apply dvd_trans ht
    apply List.dvd_prod
    exact List.mem_map.mpr ⟨z - 1, hblk, rfl⟩

end Crank.CA
