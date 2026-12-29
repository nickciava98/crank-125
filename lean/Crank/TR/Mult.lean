import Crank.TR.Main
/-!
**Teorema TR (B⁺)** (ramo T §1.4): le celle di periodo `z` sono agnostiche per `T = t^a` anche quando `z` è un
multiplo di `z(T)` abbastanza grande, per ogni `a ≥ 1`: `z ≥ 20` per `t = 5`, `z ≥ 24` per `t = 7`, `z ≥ 20` per
`t = 11`. Per `a = 1` dà il trasferimento per ogni `σ` sulle sottoprogressioni `n ≡ −1 (mod z)` delle progressioni di
Ramanujan, senza certificati.
-/
namespace Crank.TR
open Crank

theorem star_H (T z : ℕ) (hz : 1 ≤ z) (h : T * Hc (z - 1) ≤ Nat.fib z) :
    T * Oc (z - 1) ≤ Crank.CA.nF z ∧ T * (Hc (z - 1) * Oc (z - 1)) ≤ Crank.CA.nF z * Crank.CA.nF z := by
  rw [nF_eq _ hz]
  have hO := Oc_le_Hc (z - 1)
  have hOF := Oc_le (z - 1)
  rw [show z - 1 + 1 = z by omega] at hOF
  constructor
  · exact le_trans (Nat.mul_le_mul_left _ hO) h
  · calc T * (Hc (z - 1) * Oc (z - 1)) = (T * Hc (z - 1)) * Oc (z - 1) := by ring
      _ ≤ Nat.fib z * Nat.fib z := Nat.mul_le_mul h hOF

/-- **Lemma G′**: `T·H(N) ≤ F(N+1)` per `T ≤ 9` e `N ≥ 24` (un passo di 24). -/
theorem lemmaG9 (N T : ℕ) (hT : T ≤ 9) (hN : 24 ≤ N) : T * Hc N ≤ Nat.fib (N + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + 24 := ⟨N - 24, by omega⟩
  have h1 := Hc_step r
  have h2 := Hc_le r
  have h3 := fib_step r
  rw [show r + 24 + 1 = r + 25 by ring]
  calc T * Hc (r + 24) ≤ 9 * (8016 * Nat.fib (r + 1)) :=
        Nat.mul_le_mul hT (le_trans h1 (Nat.mul_le_mul_left _ h2))
    _ ≤ 75025 * Nat.fib (r + 1) := by nlinarith [Nat.zero_le (Nat.fib (r + 1))]
    _ ≤ _ := h3

theorem Hc_19 : Hc 19 = 1213 := by decide +kernel
theorem Oc_19 : Oc 19 = 490 := by decide +kernel
theorem Oc_23 : Oc 23 = 1255 := by decide +kernel
theorem Hc_4 : Hc 4 = 5 := by decide +kernel
theorem Hc_5 : Hc 5 = 8 := by decide +kernel
theorem Hc_14 : Hc 14 = 273 := by decide +kernel
theorem Hc_15 : Hc 15 = 374 := by decide +kernel

theorem ten_le (t a : ℕ) (ht : t = 5 ∨ t = 7 ∨ t = 11) (ha : 1 ≤ a) : 10 * t ^ a ≤ 11 * zt t a := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  unfold zt z1
  rcases ht with rfl | rfl | rfl <;> simp [pow_succ] <;> nlinarith [pow_pos (show 0 < 5 by norm_num) b,
    pow_pos (show 0 < 7 by norm_num) b, pow_pos (show 0 < 11 by norm_num) b]

/-- La soglia `z₀(t)`. -/
def z0 (t : ℕ) : ℕ := if t = 7 then 24 else 20

theorem zt_ge (t a : ℕ) (ht : t = 5 ∨ t = 7 ∨ t = 11) (ha : 2 ≤ a) : t * zt t 1 ≤ zt t a := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  unfold zt z1
  have : 1 ≤ t ^ b := Nat.one_le_pow _ _ (by omega)
  rcases ht with rfl | rfl | rfl <;> simp [pow_succ] <;> nlinarith

/-- **(B⁺)**: per `z = m·z(t^a) ≥ z₀(t)` le celle di periodo `z` sono buone per `t^a`, per ogni `K`. -/
theorem good_mult (t a m K : ℕ) (ht : t = 5 ∨ t = 7 ∨ t = 11) (ha : 1 ≤ a) (hz0 : z0 t ≤ zt t a * m) :
    CA.Good (zt t a * m) K (t ^ a) := by
  set z := zt t a * m with hzdef
  have hz20 : 20 ≤ z := by unfold z0 at hz0; split_ifs at hz0 <;> omega
  have hdiv : t ^ a ∣ Nat.fib z :=
    dvd_trans (dvd_fib_zt t a ht ha) (Nat.fib_dvd _ _ (Dvd.intro m rfl))
  have hT : 10 * t ^ a ≤ 11 * z := by
    have := ten_le t a ht ha
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hzdef; omega
      · exact h
    calc 10 * t ^ a ≤ 11 * zt t a := this
      _ ≤ 11 * z := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hm)
  have key : t ^ a * Oc (z - 1) ≤ Crank.CA.nF z ∧
      t ^ a * (Hc (z - 1) * Oc (z - 1)) ≤ Crank.CA.nF z * Crank.CA.nF z := by
    by_cases h49 : 49 ≤ z
    · exact star_H _ _ (by omega) (by
        have := lemmaG (z - 1) (t ^ a) (by omega) (by rw [show z - 1 + 1 = z by omega]; exact hT)
        rwa [show z - 1 + 1 = z by omega] at this)
    · by_cases h9 : t ^ a ≤ 9 ∧ 25 ≤ z
      · exact star_H _ _ (by omega) (by
          have := lemmaG9 (z - 1) (t ^ a) h9.1 (by omega)
          rwa [show z - 1 + 1 = z by omega] at this)
      · -- restano: (5, 20), (25, 25), (7, 24), (11, 20), (11, 30), (11, 40)
        rw [nF_eq _ (by omega)]
        have hsmall : (t ^ a = 5 ∧ z = 20) ∨ (t ^ a = 25 ∧ z = 25) ∨ (t ^ a = 7 ∧ z = 24) ∨
            (t ^ a = 11 ∧ (z = 20 ∨ z = 30 ∨ z = 40)) := by
          rcases (show a = 1 ∨ 2 ≤ a by omega) with rfl | ha2
          · have e : zt t 1 = z1 t := by simp [zt]
            rw [e] at hzdef
            unfold z1 at hzdef
            unfold z0 at hz0
            rcases ht with rfl | rfl | rfl <;> simp at hzdef hz0 h9 ⊢
            · have : m ≤ 9 := by omega
              interval_cases m <;> omega
            · have : m ≤ 6 := by omega
              interval_cases m <;> omega
            · have : m ≤ 4 := by omega
              interval_cases m <;> omega
          · have hg := zt_ge t a ht ha2
            have hm : 1 ≤ m := by
              rcases Nat.eq_zero_or_pos m with h | h
              · rw [h] at hzdef; omega
              · exact h
            have hz' : zt t a ≤ z := Nat.le_mul_of_pos_right _ hm
            have e : zt t 1 = z1 t := by simp [zt]
            rw [e] at hg
            unfold z1 at hg
            rcases ht with rfl | rfl | rfl <;> simp at hg
            · -- t = 5: 25 ≤ zt ≤ z < 49 forza a = 2, m = 1
              have ha2' : a = 2 := by
                by_contra hne
                have := zt_ge 5 a (Or.inl rfl) ha2
                have h3 : 125 ≤ zt 5 a := by
                  obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
                  unfold zt z1; simp [pow_succ]
                  nlinarith [Nat.one_le_pow b 5 (by norm_num)]
                omega
              subst ha2'
              have e2 : zt 5 2 = 25 := by decide
              rw [e2] at hzdef
              have : m = 1 := by omega
              subst this
              exact Or.inr (Or.inl ⟨by norm_num, by omega⟩)
            · omega
            · omega
        rcases hsmall with ⟨hT', hz'⟩ | ⟨hT', hz'⟩ | ⟨hT', hz'⟩ | ⟨hT', hz' | hz' | hz'⟩ <;>
          rw [hT', hz'] <;> norm_num
        · rw [Hc_19, Oc_19]; decide
        · rw [Hc_24, Oc_24]; decide
        · rw [Hc_23, Oc_23]; decide
        · rw [Hc_19, Oc_19]; decide
        · have hs := Hc_split 24 5 (by norm_num)
          rw [Hc_24, Hc_23, Hc_5, Hc_4] at hs
          have hO := Oc_le_Hc 29
          rw [show (24 : ℕ) + 5 = 29 from rfl] at hs
          have hF : Nat.fib 30 = 832040 := by decide
          constructor
          · nlinarith
          · have hOF := Oc_le 29
            rw [show 29 + 1 = 30 from rfl, hF] at hOF
            nlinarith
        · have hs := Hc_split 24 15 (by norm_num)
          rw [Hc_24, Hc_23, Hc_15, Hc_14] at hs
          have hO := Oc_le_Hc 39
          rw [show (24 : ℕ) + 15 = 39 from rfl] at hs
          have hF : Nat.fib 40 = 102334155 := by decide
          constructor
          · nlinarith
          · have hOF := Oc_le 39
            rw [show 39 + 1 = 40 from rfl, hF] at hOF
            nlinarith
  exact good_gen z (t ^ a) K (by omega) (by rw [nF_eq _ (by omega)]; exact hdiv) key.1 key.2

/-- **Teorema di trasferimento (B⁺)**: `T = t^a` (`a ≥ 1`), `z` multiplo di `z(T)` con `z ≥ z₀(t)`, ogni `K`, ogni
`σ`; senza certificati. -/
theorem transfer_mult (t a m K : ℕ) (ht : t = 5 ∨ t = 7 ∨ t = 11) (ha : 1 ≤ a) (hz0 : z0 t ≤ zt t a * m)
    (σ : List ℕ → ℕ) (i : ℕ) (hi : i < t ^ a) :
    t ^ a * (((wordsOf (zt t a * m * K + zt t a * m - 1)).filter
        (fun y => ordered y && decide (σ y % t ^ a = i))).length +
      ((CA.E (zt t a * m * K + zt t a * m - 1)).filter
        (fun x => CA.s (zt t a * m) K (t ^ a) σ x = i)).length) =
      Nat.fib (zt t a * m * K + zt t a * m) := by
  have hT : 0 < t ^ a := pow_pos (by rcases ht with rfl | rfl | rfl <;> norm_num) _
  have h20 : 20 ≤ zt t a * m := by unfold z0 at hz0; split_ifs at hz0 <;> omega
  have := transfer_good (zt t a * m) K (t ^ a) hT (good_mult t a m K ht ha hz0) σ i hi
  rwa [show zt t a * m * K + zt t a * m - 1 + 1 = zt t a * m * K + zt t a * m by omega] at this

end Crank.TR

namespace Crank.TR
open Crank

/-- Le celle di periodo `z` sono un sistema di celle modulo `T` appena `T ∣ F(z)`: senza nessun limite sulle ordinate. -/
theorem cells_gen (z T K : ℕ) (hz : 3 ≤ z) (hdiv : T ∣ Crank.CA.nF z) :
    Cells (wordsOf (z * K + z - 1)) (Crank.CA.cell z K) T := by
  have h : ∀ x ∈ wordsOf (z * K + z - 1), (x ∈ Crank.CA.cw z K x ∧ (Crank.CA.cw z K x).Nodup ∧
      ∀ y ∈ Crank.CA.cw z K x, y ∈ wordsOf (z * K + z - 1) ∧ Crank.CA.cell z K y = Crank.CA.cell z K x) ∧
      T ∣ (Crank.CA.cell z K x).length := by
    intro x hxW
    obtain ⟨hw, hws⟩ := (mem_wordsOf _ x).mp hxW
    have hd : ∃ gs xs tl, Crank.CA.IsAsm z K x gs xs tl := by
      rcases Crank.CA.shape_of z K (by omega) x hw hws with ⟨L, P, f, Q, hx, hP, hf, hfs, hQ, hLK, hpc⟩ |
        ⟨L, R, P, f, M, g, Q, hx, hP, hf, hfs, hg, hgs, hQ, hM, hMs, hLR, hRK, hpc⟩
      · exact (Crank.CA.one_bound z K L hz x P f Q hx hP hf hfs hQ hLK hpc).1
      · exact (Crank.CA.two_bound z K L R hz x P f M g Q hx hP hf hfs hg hgs hQ hM hMs hLR hpc).1
    obtain ⟨gs, xs, tl, hd⟩ := hd
    exact Crank.CA.struct_of z K T (by omega) hdiv x hxW gs xs tl hd
  exact ⟨fun x hx => (h x hx).1.1, fun x hx => (h x hx).1.2.1, fun x hx => (h x hx).1.2.2, fun x hx => (h x hx).2⟩

/-- **(C) senza agnosticità**: su celle di periodo `z` qualunque con `T ∣ F(z)` (anche `z = T = 5`), una statistica
`r` valida sulle non ordinate si completa sulle ordinate e vale l'identità dei conteggi. -/
theorem converse_gen (z K T : ℕ) (hz : 3 ≤ z) (hT : 0 < T) (hdiv : T ∣ Crank.CA.nF z) (r : List ℕ → ℕ)
    (hr : ValidA (wordsOf (z * K + z - 1)) (CA.cell z K) T (fun y => !ordered y) r) (i : ℕ) (hi : i < T) :
    T * (((CA.E (z * K + z - 1)).filter (fun y => decide (r y % T = i))).length +
      ((wordsOf (z * K + z - 1)).filter (fun x => ordered x &&
        decide (sA (CA.cell z K) T (fun y => !ordered y) r x = i))).length) = Nat.fib (z * K + z - 1 + 1) := by
  have h := transfer (CA.cell z K) T hT (fun y => !ordered y) r _ (wordsOf_nodup _) (cells_gen z T K hz hdiv) hr i hi
  simp only [Bool.not_not] at h
  rw [filter_E, wordsOf_length] at h
  exact h

end Crank.TR
