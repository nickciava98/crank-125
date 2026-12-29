import Crank.TR.Main
import Pi.C125

/-!
# A crank modulo 125 for the gap (Corollary 1.2 of the article)

`c(n) = F(n+1) − p(n)` counts the compositions of `n` into parts 1 and 2 that are not partitions (`Crank.CA.E n`).
For `n ≡ 124 (mod 125)` the statistic `s_σ` of the transfer theorem, applied to `σ = enc ∘ crank₁₂₅ ∘ Ψ`, takes each
of its 125 values on exactly `c(n)/125` elements of `E_n`.

The two steps are `TA.C125` (project `lean-pi`) and the transfer theorem `Crank.TR.equi_pow` with
`Crank.CA.sig_words` (project `lean`; the form `equi_parts` would add the certificates of `t = 7, 11` through `Adm`).
-/

namespace Gap

open Crank Finset

/-- The 125 values of `crank₁₂₅` as the integers `0, …, 124`. -/
def enc (c : ZMod 5 × ZMod 5 × ZMod 5) : ℕ := c.1.val + 5 * c.2.1.val + 25 * c.2.2.val

/-- Inverse of `enc` on `0, …, 124`. -/
def dec (i : ℕ) : ZMod 5 × ZMod 5 × ZMod 5 := ((i : ZMod 5), ((i / 5 : ℕ) : ZMod 5), ((i / 25 : ℕ) : ZMod 5))

theorem enc_lt : ∀ c : ZMod 5 × ZMod 5 × ZMod 5, enc c < 125 := by decide +kernel

theorem dec_enc : ∀ c : ZMod 5 × ZMod 5 × ZMod 5, dec (enc c) = c := by decide +kernel

theorem enc_dec : ∀ i < 125, enc (dec i) = i := by decide +kernel

theorem enc_eq_iff (c : ZMod 5 × ZMod 5 × ZMod 5) (i : ℕ) (hi : i < 125) : enc c = i ↔ c = dec i := by
  constructor
  · rintro rfl; exact (dec_enc c).symm
  · rintro rfl; exact enc_dec i hi

theorem sum_eq (m : Multiset ℕ) (h : m.sum % 25 = 24) : m.sum = 25 * (m.sum / 25) + 24 := by omega

/-- `crank₁₂₅` read on a multiset of parts, through the bijection between partitions and Young diagrams; `0` off
the progression `n ≡ 24 (mod 25)`. -/
noncomputable def F (α j : ZMod 5) (m : Multiset ℕ) : ℤ :=
  if h : (∀ x ∈ m, 0 < x) ∧ m.sum % 25 = 24 then
    (enc (TA.crank125 α j (m.sum / 25)
      ((Abacus.youngEquivPartition _).symm ⟨m, fun hx => h.1 _ hx, sum_eq m h.2⟩)) : ℤ)
  else 0

theorem crank_congr (α j : ZMod 5) (K₁ K₂ : ℕ) (h : K₁ = K₂) (π₁ : (25 * K₁ + 24).Partition)
    (π₂ : (25 * K₂ + 24).Partition) (hp : π₁.parts = π₂.parts) :
    TA.crank125 α j K₁ ((Abacus.youngEquivPartition _).symm π₁) =
      TA.crank125 α j K₂ ((Abacus.youngEquivPartition _).symm π₂) := by
  subst h
  have : π₁ = π₂ := by cases π₁; cases π₂; simp_all
  rw [this]

theorem F_eq (α j : ZMod 5) (K : ℕ) (π : (25 * K + 24).Partition) :
    F α j π.parts = (enc (TA.crank125 α j K ((Abacus.youngEquivPartition _).symm π)) : ℤ) := by
  have hs : π.parts.sum = 25 * K + 24 := π.parts_sum
  have h : (∀ x ∈ π.parts, 0 < x) ∧ π.parts.sum % 25 = 24 := ⟨fun x hx => π.parts_pos hx, by omega⟩
  rw [F]
  split_ifs
  congr 2
  exact crank_congr α j _ _ (by omega) _ _ rfl

theorem F_mod (α j : ZMod 5) (K : ℕ) (π : (25 * K + 24).Partition) :
    (F α j π.parts % ((125 : ℕ) : ℤ)).toNat = enc (TA.crank125 α j K ((Abacus.youngEquivPartition _).symm π)) := by
  rw [F_eq]
  have := enc_lt (TA.crank125 α j K ((Abacus.youngEquivPartition _).symm π))
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast this)]
  simp

open Classical in
/-- **Step 1** (Theorem C125 on `Nat.Partition`): `σ = enc ∘ crank₁₂₅` is equidistributed modulo 125 on the
partitions of `n = 25K + 24`, `K ≡ 2, 3, 4 (mod 5)`. -/
theorem F_equi (α j : ZMod 5) (hα : α ≠ 0) (hj : j ≠ 0) (K : ℕ) (hK : K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4)
    (i : ℕ) (hi : i < 125) :
    125 * (univ.filter (fun π : (25 * K + 24).Partition => (F α j π.parts % ((125 : ℕ) : ℤ)).toNat = i)).card =
      Fintype.card (25 * K + 24).Partition := by
  have h1 : (univ.filter (fun π : (25 * K + 24).Partition => (F α j π.parts % ((125 : ℕ) : ℤ)).toNat = i)).card =
      Nat.card {μ : {μ : YoungDiagram // μ.card = 25 * K + 24} // TA.crank125 α j K μ = dec i} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Abacus.youngEquivPartition _).subtypeEquiv ?_).symm
    intro μ
    rw [F_mod, Equiv.symm_apply_apply, enc_eq_iff _ _ hi]
  rw [h1]
  exact TA.C125 α j hα hj K hK (dec i)

/-- `|E_n| + p(n) = F(n + 1)`: the non-partition compositions are `c(n)`. -/
theorem E_len (n : ℕ) : (CA.E n).length + Fintype.card n.Partition = Nat.fib (n + 1) := by
  have h1 := CA.E_len' n
  have h2 := CA.card_words_parts n (fun _ => True)
  have h3 : ((wordsOf n).filter (fun w => ordered w && decide True)).length =
      ((wordsOf n).filter ordered).length := by simp
  have h4 : (univ.filter (fun π : n.Partition => True)).card = Fintype.card n.Partition := by simp
  rw [h3, h4] at h2
  rw [← h2, h1, TR.wordsOf_length]

theorem zt53 : TR.zt 5 3 = 125 := by decide

/-- **Corollary 1.2 (a crank modulo 125 for the gap).** For `n = 125K + 124`, `α, j ≢ 0 (mod 5)` and every residue
`i < 125`, the statistic `s_σ` of the transfer theorem with `σ = enc ∘ crank₁₂₅ ∘ Ψ` takes the value `i` on exactly
`c(n)/125` of the `c(n) = F(n+1) − p(n)` compositions of `n` into 1 and 2 that are not partitions. -/
theorem gap125 (α j : ZMod 5) (hα : α ≠ 0) (hj : j ≠ 0) (K : ℕ) (i : ℕ) (hi : i < 125) :
    125 * ((CA.E (125 * K + 124)).filter
        (fun x => CA.s 125 K 125 (CA.sigW (F α j) 125) x = i)).length =
      Nat.fib (125 * K + 125) - Fintype.card (125 * K + 124).Partition := by
  have hF : ∀ i < 5 ^ 3, 5 ^ 3 * (univ.filter (fun π : (TR.zt 5 3 * K + TR.zt 5 3 - 1).Partition =>
      (F α j π.parts % ((5 ^ 3 : ℕ) : ℤ)).toNat = i)).card =
        Fintype.card (TR.zt 5 3 * K + TR.zt 5 3 - 1).Partition := by
    intro i hi
    have hn : TR.zt 5 3 * K + TR.zt 5 3 - 1 = 25 * (5 * K + 4) + 24 := by rw [zt53]; omega
    rw [hn]
    exact F_equi α j hα hj (5 * K + 4) (Or.inr (Or.inr (by omega))) i (by norm_num at hi ⊢; omega)
  have h := TR.equi_pow 5 3 K (Or.inl rfl) (by norm_num) (CA.sigW (F α j) (5 ^ 3))
    (fun j' hj' => CA.sig_words (F α j) _ _ (by norm_num) hF j' hj') i (by norm_num; omega)
  have hE := E_len (125 * K + 124)
  rw [show 125 * K + 124 + 1 = 125 * K + 125 by omega] at hE
  rw [zt53, show (5 : ℕ) ^ 3 = 125 by norm_num, show 125 * K + 125 - 1 = 125 * K + 124 by omega] at h
  rw [h]
  omega

/-- Corollary: `125 ∣ c(n)` for `n ≡ 124 (mod 125)`. -/
theorem dvd_gap (K : ℕ) : 125 ∣ Nat.fib (125 * K + 125) - Fintype.card (125 * K + 124).Partition :=
  ⟨_, (gap125 1 1 one_ne_zero one_ne_zero K 0 (by norm_num)).symm⟩

end Gap

#print axioms Gap.F_equi
#print axioms Gap.E_len
#print axioms Gap.gap125
#print axioms Gap.dvd_gap
