import Crank.Link
import Crank.CertA
import Crank.CertD0
import Crank.CertD1
import Crank.CertD2
import Crank.CertD3
import Crank.CertD4
/-!
Le celle a due blocchi (classi C0, C1, D del preprint §4.3) sono valide: corse della parola di mezzo come termini del
modello, Lemma T e certificati.
-/
namespace Crank

theorem chkDc_ctxs : chkDc ctxs 37 = true := by
  have e : ctxs = (ctxs.drop 0).take 5 ++ (ctxs.drop 5).take 5 ++ (ctxs.drop 10).take 5 ++
      (ctxs.drop 15).take 5 ++ (ctxs.drop 20).take 5 := by decide
  rw [e]
  simp only [chkDc, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨boxD0, boxD1⟩, boxD2⟩, boxD3⟩, boxD4⟩

theorem fin4_eq (q : Fin 4 → ℕ) : q = ![q 0, q 1, q 2, q 3] := by
  funext i; fin_cases i <;> rfl

/-- **D**: ogni cella di classe D è valida. -/
theorem certD (x) (hx : x ∈ ctxs) (p : Fin 4 → ℕ) (hp : p 1 ≤ p 2) : validM 5 msD x p = true := by
  refine validM_of_box (A := 4) x (ctxSmall_mono (by norm_num) (ctxs_small x hx)) msD msD_small
    (fun p => p 1 ≤ p 2) (fun p q h hp => by have := (h.2.2 1 2 0 (by omega)).mp; simp at this; exact this hp) ?_ p hp
  intro q hq hc
  have h1 := chkDc_ctxs
  unfold chkDc at h1
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
  rw [fin4_eq q]
  rcases h1 x hx (q 0) (by have := hq 0; omega) (q 1) (by have := hq 1; omega) (q 2) (by have := hq 2; omega)
    with h | h
  · exact absurd hc h
  · exact h (q 3) (by have := hq 3; omega)

theorem runs_sum : ∀ M : List ℕ, IsWord M → M.sum = (runs M).sum + 2 * ((runs M).length - 1)
  | [], _ => rfl
  | x :: M, hw => by
    obtain ⟨hx, hM⟩ := isWord_cons.mp hw
    have ih := runs_sum M hM
    obtain ⟨h, t, e⟩ := runs_cons_eq M
    rw [e] at ih
    rcases hx with rfl | rfl
    · simp only [runs_cons, e, show (1 : ℕ) ≠ 2 by decide, ite_false, List.headD_cons, List.tail_cons,
        List.sum_cons, List.length_cons]
      simp at ih; omega
    · simp only [runs_cons, e, ite_true, List.sum_cons, List.length_cons]
      simp at ih ⊢; omega

theorem getLastD_eq (l : List ℕ) (h : l ≠ []) : l.getLastD 0 = l.getLast h := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]; rfl

theorem runs_fMg (f M g : List ℕ) (y : ℕ) (us : List ℕ) (hM : runs M = y :: us) :
    runs (f ++ M ++ g) = glue ((runs f).dropLast ++ [(runs f).getLastD 0 + y] ++ us) (runs g) := by
  rw [runs_append, runs_append, hM, glue_eq _ (runs_ne_nil f), getLastD_eq _ (runs_ne_nil f)]

theorem glue_end (A : List ℕ) (z : ℕ) (g : List ℕ) :
    glue (A ++ [z]) (runs g) = A ++ [z + (runs g).headD 0] ++ (runs g).tail := by
  obtain ⟨h, t, e⟩ := runs_cons_eq g
  rw [e, glue_eq _ (by simp)]; simp

/-- I membri di una cella a due blocchi, come coppie di riempimenti. -/
def FG : List (List ℕ × List ℕ) := fills.flatMap fun f => fills.map fun g => (f, g)

theorem ms_FG {d : ℕ} (r : List ℕ → List ℕ → List (Tm d)) :
    (fills.flatMap fun f => fills.map fun g => r f g) = FG.map (fun fg => r fg.1 fg.2) := by
  simp only [FG, List.map_flatMap, List.map_map]; rfl

theorem fg_mem {fg : List ℕ × List ℕ} (h : fg ∈ FG) : fg.1 ∈ fills ∧ fg.2 ∈ fills := by
  simp only [FG, List.mem_flatMap, List.mem_map] at h
  obtain ⟨f, hf, g, hg, rfl⟩ := h
  exact ⟨hf, hg⟩

theorem nondecr_eq_iff (a b : List ℕ) : nondecr a = nondecr b ↔ (a.IsChain (· ≤ ·) ↔ b.IsChain (· ≤ ·)) := by
  rw [Bool.eq_iff_iff, nondecr_iff, nondecr_iff]

theorem chain_wrap (a b : Option ℕ) (B : List ℕ) (u v : ℕ) (hu : B.head? = some u) (hv : B.getLast? = some v) :
    (a.toList ++ B ++ b.toList).IsChain (· ≤ ·) ↔ B.IsChain (· ≤ ·) ∧ (∀ x ∈ a, x ≤ u) ∧ (∀ y ∈ b, v ≤ y) := by
  have hB : B ≠ [] := by rintro rfl; simp at hu
  rw [List.isChain_append, List.isChain_append, List.getLast?_append_of_ne_nil _ hB, toList_getLast?,
    toList_head?, hu, hv]
  simp only [chain_toList, true_and, and_true, Option.mem_def, Option.some.injEq, forall_eq']
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- Contrarre una catena interna alla coppia (primo, ultimo) non cambia l'ordine. -/
theorem chain_collapse (A C : List ℕ) (B : List ℕ) (u v : ℕ) (hu : B.head? = some u) (hv : B.getLast? = some v)
    (hc : B.IsChain (· ≤ ·)) :
    (A ++ B ++ C).IsChain (· ≤ ·) ↔ (A ++ [u, v] ++ C).IsChain (· ≤ ·) := by
  have hB : B ≠ [] := by rintro rfl; simp at hu
  have huv : u ≤ v := chain_le_last B hc u (List.mem_of_head? hu) v hv
  rw [chain_split3 A B C hB, chain_split3 A [u, v] C (by simp), chain_wrap _ _ B u v hu hv,
    chain_wrap _ _ [u, v] u v rfl rfl]
  simp [hc, huv]

theorem evR_split {d : ℕ} (p : Fin d → ℕ) (l l' : List ℕ) (T : List (Tm d)) :
    evR p (l.map cst ++ T ++ l'.map cst) = l ++ T.map (Tm.ev p) ++ l' := by
  simp [evR, List.map_append, Function.comp_def]

theorem runs_C0 (f M g : List ℕ) (y : ℕ) (hM : runs M = [y]) :
    runs (f ++ M ++ g) = evR ![y] (rC0 f g) := by
  rw [runs_fMg f M g y [] hM, List.append_nil, glue_end, rC0, evR_split]
  simp [Tm.ev, var]; ring

theorem runs_C1 (f M g : List ℕ) (y t : ℕ) (hM : runs M = [y, t]) :
    runs (f ++ M ++ g) = evR ![y, t] (rC1 f g) := by
  rw [runs_fMg f M g y [t] hM, glue_end, rC1, evR_split]
  simp [Tm.ev, var]; ring

theorem runs_Dreal (f M g : List ℕ) (y x : ℕ) (I : List ℕ) (hM : runs M = y :: (I ++ [x])) :
    runs (f ++ M ++ g) = ((runs f).dropLast ++ [(runs f).getLastD 0 + y]) ++ I ++
      ([x + (runs g).headD 0] ++ (runs g).tail) := by
  rw [runs_fMg f M g y _ hM, ← List.append_assoc, glue_end]; simp

theorem runs_Dmodel (f g : List ℕ) (y u x' x : ℕ) :
    evR ![y, u, x', x] (rD f g) = ((runs f).dropLast ++ [(runs f).getLastD 0 + y]) ++ [u, x'] ++
      ([x + (runs g).headD 0] ++ (runs g).tail) := by
  rw [rD, evR_split]; simp [Tm.ev, var, cst]; ring_nf

theorem mokB_collapse (Pe : Bool) (e q : Option ℕ) (A B I : List ℕ) (u v : ℕ) (hA : A ≠ [])
    (hu : I.head? = some u) (hv : I.getLast? = some v) (hc : I.IsChain (· ≤ ·)) :
    mokB Pe e q (A ++ I ++ B) = mokB Pe e q (A ++ [u, v] ++ B) := by
  unfold mokB
  split
  · have e2 : ∀ J : List ℕ, (A ++ J ++ B).tail ++ q.toList = A.tail ++ J ++ (B ++ q.toList) := by
      intro J; rw [List.append_assoc, tail_append_of_ne hA]; simp
    rw [nondecr_eq_iff, e2, e2]
    exact chain_collapse _ _ I u v hu hv hc
  · rw [nondecr_eq_iff]
    have e1 : ∀ J : List ℕ, e.toList ++ (A ++ J ++ B) ++ q.toList = (e.toList ++ A) ++ J ++ (B ++ q.toList) := by
      intro J; simp
    rw [e1, e1]
    exact chain_collapse _ _ I u v hu hv hc

theorem mval_collapse (Pe Qe : Bool) (A B I : List ℕ) (u v : ℕ) (hA : A ≠ []) (hB : B ≠ []) :
    mval Pe Qe (A ++ I ++ B) = mval Pe Qe (A ++ [u, v] ++ B) + (2 - (I.length : ℤ)) := by
  obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hA
  have hl : ∀ J : List ℕ, (a :: A' ++ J ++ B).getLastD 0 = B.getLastD 0 := by
    intro J; rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ hB]
  unfold mval
  rw [hl, hl]
  simp only [List.cons_append, List.headD_cons, List.length_cons, List.length_append]
  push_cast; simp; ring

end Crank
