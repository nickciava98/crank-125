import Crank.TR.Bound
import Crank.TR.Fib
/-!
**Lemma G** (ramo T §4): `H(N) ≤ F(N+1)`, `H` cresce, `H(A+B) ≤ H(A)H(B) + H(A−1)H(B−1)` (taglio dopo la cella `A`),
quindi `H(N+24) ≤ 8016·H(N)`; con `F(N+25) ≥ 75025·F(N+1)` segue `T·H(N) ≤ F(N+1)` per `N ≥ 48` e `10T ≤ 11(N+1)`.
-/
namespace Crank.TR
open Crank

theorem wordsOf_length : ∀ N, (wordsOf N).length = Nat.fib (N + 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have e : (wordsOf (n + 2)).length = (wordsOf (n + 1)).length + (wordsOf n).length := by
      simp only [wordsOf, List.length_append, List.length_map]
    rw [e, wordsOf_length (n + 1), wordsOf_length n, show n + 2 + 1 = n + 1 + 2 by ring, Nat.fib_add_two (n := n + 1)]
    omega

theorem nF_eq (z : ℕ) (hz : 1 ≤ z) : Crank.CA.nF z = Nat.fib z := by
  unfold Crank.CA.nF; rw [wordsOf_length]; congr 1; omega

theorem nondecr_dropLast (B : List ℕ) (h : nondecr B = true) : nondecr B.dropLast = true := by
  rcases List.eq_nil_or_concat B with rfl | ⟨L, b, rfl⟩
  · rfl
  · rw [List.concat_eq_append] at *
    rw [List.dropLast_concat]; exact nondecr_infix [] L [b] (by simpa using h)

theorem almost_of_ordered (f : List ℕ) (h : ordered f = true) : almost f = true := by
  rw [ordered_runs] at h; exact nondecr_dropLast _ h

theorem Oc_le_Hc (N : ℕ) : Oc N ≤ Hc N :=
  Crank.CA.filter_len_mono _ _ _ (fun f _ hf => almost_of_ordered f hf)

theorem Hc_le (N : ℕ) : Hc N ≤ Nat.fib (N + 1) := by
  unfold Hc; rw [← wordsOf_length]; exact List.length_filter_le _ _

theorem Oc_le (N : ℕ) : Oc N ≤ Nat.fib (N + 1) := le_trans (Oc_le_Hc N) (Hc_le N)

theorem almost_one (w : List ℕ) : almost (1 :: w) = almost w := by
  unfold almost; rw [runs_cons]; simp

theorem Hc_mono (N : ℕ) : Hc N ≤ Hc (N + 1) := by
  rcases N with _ | n
  · decide
  · unfold Hc
    rw [show n + 1 + 1 = n + 2 by ring]
    simp only [wordsOf, List.filter_append, List.length_append]
    have : ((wordsOf (n + 1)).map (1 :: ·)).filter almost = ((wordsOf (n + 1)).filter almost).map (1 :: ·) := by
      rw [List.filter_map]; congr 1; try (funext w; simp [almost_one])
    rw [this, List.length_map]; omega

/-- Ogni parola di somma `A + B` (`B ≥ 1`) si taglia dopo la cella `A`, oppure un domino copre le celle `A, A+1`. -/
theorem split_word : ∀ (A B : ℕ) (w : List ℕ), 1 ≤ B → IsWord w → w.sum = A + B →
    (∃ u v, w = u ++ v ∧ IsWord u ∧ u.sum = A ∧ IsWord v ∧ v.sum = B) ∨
    (1 ≤ A ∧ ∃ u v, w = u ++ [2] ++ v ∧ IsWord u ∧ u.sum = A - 1 ∧ IsWord v ∧ v.sum = B - 1)
  | 0, B, w, _, hw, hs => Or.inl ⟨[], w, rfl, by simp [IsWord], rfl, hw, by simpa using hs⟩
  | A + 1, B, [], _, _, hs => by simp at hs; omega
  | A + 1, B, x :: w, hB, hw, hs => by
    obtain ⟨hx, hw'⟩ := isWord_cons.mp hw
    rcases hx with rfl | rfl
    · have hs' : w.sum = A + B := by simp at hs; omega
      rcases split_word A B w hB hw' hs' with ⟨u, v, rfl, hu, hus, hv, hvs⟩ | ⟨hA, u, v, rfl, hu, hus, hv, hvs⟩
      · exact Or.inl ⟨1 :: u, v, rfl, isWord_cons.mpr ⟨Or.inl rfl, hu⟩, by simp [hus]; ring, hv, hvs⟩
      · exact Or.inr ⟨by omega, 1 :: u, v, rfl, isWord_cons.mpr ⟨Or.inl rfl, hu⟩, by simp [hus]; omega, hv, hvs⟩
    · rcases A with _ | A
      · have hs' : w.sum = B - 1 := by simp at hs; omega
        exact Or.inr ⟨le_refl _, [], w, rfl, by simp [IsWord], rfl, hw', hs'⟩
      · have hs' : w.sum = A + B := by simp at hs; omega
        rcases split_word A B w hB hw' hs' with ⟨u, v, rfl, hu, hus, hv, hvs⟩ | ⟨hA, u, v, rfl, hu, hus, hv, hvs⟩
        · exact Or.inl ⟨2 :: u, v, rfl, isWord_cons.mpr ⟨Or.inr rfl, hu⟩, by simp [hus]; ring, hv, hvs⟩
        · exact Or.inr ⟨by omega, 2 :: u, v, rfl, isWord_cons.mpr ⟨Or.inr rfl, hu⟩, by simp [hus]; omega, hv, hvs⟩

theorem dl_cons (c b : ℕ) (V : List ℕ) : (c :: (V ++ [b])).dropLast = c :: V := by
  rw [← List.cons_append, List.dropLast_concat]

theorem almost_cut (u v : List ℕ) (h : almost (u ++ v) = true) : almost u = true ∧ almost v = true := by
  obtain ⟨c, hc⟩ := glue_split (runs u) (runs v) (runs_ne_nil u) (runs_ne_nil v)
  unfold almost at *
  rw [runs_append, hc] at h
  rw [← dropLast_tail (runs u)]
  generalize (runs u).dropLast = D at h ⊢
  generalize (runs v).tail = V at h ⊢
  constructor
  · rcases D with _ | ⟨d, D⟩
    · rfl
    · have e : ((d :: D) ++ c :: V).tail.dropLast = D ++ (c :: V).dropLast := by
        simp [List.dropLast_append_of_ne_nil]
      rw [e] at h
      simpa using nondecr_infix [] D (c :: V).dropLast (by simpa using h)
  · rcases List.eq_nil_or_concat V with hV | ⟨V', b, hV⟩
    · rw [hV]; rfl
    · rw [List.concat_eq_append] at hV
      have e : (D ++ c :: V).tail.dropLast = (D ++ [c]).tail ++ V' := by
        rw [hV]
        rcases D with _ | ⟨d, D⟩
        · simp [dl_cons]
        · simp [List.dropLast_append_of_ne_nil, dl_cons]
      rw [e] at h
      rw [hV, List.dropLast_concat]
      exact nondecr_infix (D ++ [c]).tail V' [] (by simpa using h)

theorem almost_dom (u v : List ℕ) (h : almost (u ++ [2] ++ v) = true) : almost u = true ∧ almost v = true := by
  unfold almost at *
  rw [Crank.CA.runs_sep] at h
  obtain ⟨r0, ru, hu⟩ := runs_cons_eq u
  obtain ⟨s0, rv, hv⟩ := runs_cons_eq v
  rw [hu, hv] at h ⊢
  simp only [List.cons_append, List.tail_cons] at h ⊢
  rw [List.dropLast_append_of_ne_nil (by simp)] at h
  constructor
  · exact nondecr_dropLast ru (nondecr_infix [] ru (s0 :: rv).dropLast (by simpa using h))
  · rcases List.eq_nil_or_concat rv with hr | ⟨R, b, hr⟩
    · rw [hr]; rfl
    · rw [List.concat_eq_append] at hr
      rw [hr] at h ⊢
      rw [List.dropLast_concat]
      have e : (s0 :: (R ++ [b])).dropLast = s0 :: R := by
        rw [← List.cons_append, List.dropLast_concat]
      rw [e] at h
      exact nondecr_infix (ru ++ [s0]) R [] (by simpa using h)

/-- **Taglio**: `H(A+B) ≤ H(A)·H(B) + H(A−1)·H(B−1)` per `B ≥ 1`. -/
theorem Hc_split (A B : ℕ) (hB : 1 ≤ B) : Hc (A + B) ≤ Hc A * Hc B + Hc (A - 1) * Hc (B - 1) := by
  classical
  let SA := ((wordsOf A).filter almost).toFinset
  let SB := ((wordsOf B).filter almost).toFinset
  let SA' := ((wordsOf (A - 1)).filter almost).toFinset
  let SB' := ((wordsOf (B - 1)).filter almost).toFinset
  have hcard : ∀ N, ((wordsOf N).filter almost).toFinset.card = Hc N := fun N =>
    List.toFinset_card_of_nodup ((wordsOf_nodup N).filter _)
  have hsub : ((wordsOf (A + B)).filter almost).toFinset ⊆
      (SA ×ˢ SB).image (fun uv => uv.1 ++ uv.2) ∪ (SA' ×ˢ SB').image (fun uv => uv.1 ++ [2] ++ uv.2) := by
    intro w hw
    simp only [List.mem_toFinset, List.mem_filter] at hw
    obtain ⟨hwW, ha⟩ := hw
    obtain ⟨hw, hs⟩ := (mem_wordsOf _ w).mp hwW
    rcases split_word A B w hB hw hs with ⟨u, v, rfl, hu, hus, hv, hvs⟩ | ⟨_, u, v, rfl, hu, hus, hv, hvs⟩
    · obtain ⟨h1, h2⟩ := almost_cut u v ha
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩
      simp only [Finset.mem_product, SA, SB, List.mem_toFinset, List.mem_filter]
      exact ⟨⟨(mem_wordsOf _ u).mpr ⟨hu, hus⟩, h1⟩, (mem_wordsOf _ v).mpr ⟨hv, hvs⟩, h2⟩
    · obtain ⟨h1, h2⟩ := almost_dom u v ha
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩
      simp only [Finset.mem_product, SA', SB', List.mem_toFinset, List.mem_filter]
      exact ⟨⟨(mem_wordsOf _ u).mpr ⟨hu, hus⟩, h1⟩, (mem_wordsOf _ v).mpr ⟨hv, hvs⟩, h2⟩
  have := Finset.card_le_card hsub
  rw [hcard] at this
  calc Hc (A + B) ≤ _ := this
    _ ≤ ((SA ×ˢ SB).image (fun uv => uv.1 ++ uv.2)).card + ((SA' ×ˢ SB').image (fun uv => uv.1 ++ [2] ++ uv.2)).card :=
        Finset.card_union_le _ _
    _ ≤ (SA ×ˢ SB).card + (SA' ×ˢ SB').card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by rw [Finset.card_product, Finset.card_product, hcard, hcard, hcard, hcard]

theorem Hc_24 : Hc 24 = 4509 := by decide +kernel
theorem Hc_23 : Hc 23 = 3507 := by decide +kernel
theorem Oc_24 : Oc 24 = 1575 := by decide +kernel

theorem Hc_step (N : ℕ) : Hc (N + 24) ≤ 8016 * Hc N := by
  rcases N with _ | n
  · rw [Hc_24]; have : 1 ≤ Hc 0 := by decide
    omega
  · have h := Hc_split 24 (n + 1) (by omega)
    have hm := Hc_mono n
    rw [Hc_24, show 24 - 1 = 23 from rfl, Hc_23, show n + 1 - 1 = n by omega] at h
    rw [show n + 1 + 24 = 24 + (n + 1) by ring]
    nlinarith

theorem Hc_pow (r : ℕ) : ∀ q : ℕ, Hc (24 * q + r) ≤ 8016 ^ q * Hc r
  | 0 => by simp
  | q + 1 => by
    have := Hc_step (24 * q + r)
    rw [show 24 * (q + 1) + r = 24 * q + r + 24 by ring]
    calc Hc (24 * q + r + 24) ≤ 8016 * Hc (24 * q + r) := this
      _ ≤ 8016 * (8016 ^ q * Hc r) := Nat.mul_le_mul_left _ (Hc_pow r q)
      _ = 8016 ^ (q + 1) * Hc r := by ring

theorem fib_step (N : ℕ) : 75025 * Nat.fib (N + 1) ≤ Nat.fib (N + 25) := by
  have h := Nat.fib_add 24 N
  rw [show 24 + N + 1 = N + 25 by ring, show (25 : ℕ) = 24 + 1 from rfl] at h
  have h25 : Nat.fib 25 = 75025 := by decide
  rw [show 24 + 1 = 25 from rfl, h25] at h
  omega

theorem fib_pow (r : ℕ) : ∀ q : ℕ, 75025 ^ q * Nat.fib (r + 1) ≤ Nat.fib (24 * q + r + 1)
  | 0 => by simp
  | q + 1 => by
    have := fib_step (24 * q + r)
    rw [show 24 * (q + 1) + r + 1 = 24 * q + r + 25 by ring]
    calc 75025 ^ (q + 1) * Nat.fib (r + 1) = 75025 * (75025 ^ q * Nat.fib (r + 1)) := by ring
      _ ≤ 75025 * Nat.fib (24 * q + r + 1) := Nat.mul_le_mul_left _ (fib_pow r q)
      _ ≤ _ := this

theorem ineq_q : ∀ q : ℕ, 264 * (q + 3) * 8016 ^ (q + 2) ≤ 10 * 75025 ^ (q + 2)
  | 0 => by norm_num
  | q + 1 => by
    have ih := ineq_q q
    have e1 : (8016 : ℕ) ^ (q + 1 + 2) = 8016 ^ (q + 2) * 8016 := by rw [← pow_succ]
    have e2 : (75025 : ℕ) ^ (q + 1 + 2) = 75025 ^ (q + 2) * 75025 := by rw [← pow_succ]
    rw [e1, e2]
    generalize 8016 ^ (q + 2) = X at ih ⊢
    generalize 75025 ^ (q + 2) = Y at ih ⊢
    nlinarith [ih, Nat.zero_le (q * X), Nat.zero_le X, Nat.zero_le Y]

/-- **Lemma G**: `T·H(N) ≤ F(N+1)` se `N ≥ 48` e `10T ≤ 11(N+1)`. -/
theorem lemmaG (N T : ℕ) (hN : 48 ≤ N) (hT : 10 * T ≤ 11 * (N + 1)) : T * Hc N ≤ Nat.fib (N + 1) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 24 ∧ N = 24 * (q + 2) + r :=
    ⟨N / 24 - 2, N % 24, Nat.mod_lt _ (by norm_num), by omega⟩
  have h1 := Hc_pow r (q + 2)
  have h2 := fib_pow r (q + 2)
  have h3 := ineq_q q
  have h4 := Hc_le r
  have hT' : 10 * T ≤ 264 * (q + 3) := by omega
  have h5 : T * 8016 ^ (q + 2) ≤ 75025 ^ (q + 2) := by
    have : 10 * (T * 8016 ^ (q + 2)) ≤ 10 * 75025 ^ (q + 2) :=
      le_trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hT') h3
    omega
  calc T * Hc (24 * (q + 2) + r) ≤ T * (8016 ^ (q + 2) * Nat.fib (r + 1)) :=
        Nat.mul_le_mul_left _ (le_trans h1 (Nat.mul_le_mul_left _ h4))
    _ = (T * 8016 ^ (q + 2)) * Nat.fib (r + 1) := by ring
    _ ≤ 75025 ^ (q + 2) * Nat.fib (r + 1) := Nat.mul_le_mul_right _ h5
    _ ≤ _ := h2

/-- **Corollario G**: per `t ∈ {5, 7, 11}`, `a ≥ 2`, `T = t^a`, `z = z(T)`, le due condizioni del Lemma O. -/
theorem star_ta (t a : ℕ) (ht : t = 5 ∨ t = 7 ∨ t = 11) (ha : 2 ≤ a) :
    t ^ a * Oc (zt t a - 1) ≤ Crank.CA.nF (zt t a) ∧
      t ^ a * (Hc (zt t a - 1) * Oc (zt t a - 1)) ≤ Crank.CA.nF (zt t a) * Crank.CA.nF (zt t a) := by
  have hz1 : 1 ≤ zt t a := by
    have h1 : 0 < z1 t := by unfold z1; split_ifs <;> norm_num
    have h2 : 0 < t ^ (a - 1) := pow_pos (by omega) _
    exact Nat.mul_pos h1 h2
  rw [nF_eq _ hz1]
  have hfz : Nat.fib (zt t a - 1 + 1) = Nat.fib (zt t a) := by congr 1; omega
  -- 10·t^a ≤ 11·z
  have h10 : 10 * t ^ a ≤ 11 * zt t a := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    unfold zt z1
    rcases ht with rfl | rfl | rfl <;> simp [pow_succ] <;> nlinarith [pow_pos (show 0 < 5 by norm_num) b,
      pow_pos (show 0 < 7 by norm_num) b, pow_pos (show 0 < 11 by norm_num) b]
  by_cases h25 : t = 5 ∧ a = 2
  · obtain ⟨rfl, rfl⟩ := h25
    have hz : zt 5 2 = 25 := by decide
    rw [hz, show 25 - 1 = 24 from rfl, Oc_24, Hc_24, show Nat.fib 25 = 75025 by decide]
    norm_num
  · have hbig : 49 ≤ zt t a := by
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
      unfold zt z1
      rcases ht with rfl | rfl | rfl
      · rcases b with _ | b
        · exact absurd ⟨rfl, rfl⟩ h25
        · simp [pow_succ]; nlinarith [pow_pos (show 0 < 5 by norm_num) b]
      · simp [pow_succ]; nlinarith [pow_pos (show 0 < 7 by norm_num) b]
      · simp [pow_succ]; nlinarith [pow_pos (show 0 < 11 by norm_num) b]
    have hG := lemmaG (zt t a - 1) (t ^ a) (by omega) (by rw [show zt t a - 1 + 1 = zt t a by omega]; exact h10)
    rw [hfz] at hG
    have hO := Oc_le_Hc (zt t a - 1)
    have hOF := Oc_le (zt t a - 1)
    rw [hfz] at hOF
    constructor
    · exact le_trans (Nat.mul_le_mul_left _ hO) hG
    · calc t ^ a * (Hc (zt t a - 1) * Oc (zt t a - 1)) = (t ^ a * Hc (zt t a - 1)) * Oc (zt t a - 1) := by ring
        _ ≤ Nat.fib (zt t a) * Nat.fib (zt t a) := Nat.mul_le_mul hG hOF

end Crank.TR
