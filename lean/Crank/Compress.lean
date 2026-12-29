import Mathlib
/-!
**Lemma T** (compressione, preprint §4.4), in forma generale: ogni vettore di parametri naturali è equivalente a uno
in `[0, d(A+5)]^d`, dove «equivalente» vuol dire stessi resti mod 5, stesse soglie `c ≤ pᵢ` e stessi confronti
`pᵢ + c ≤ pⱼ` per ogni `c ≤ A + 1`.
-/
namespace Crank

/-- Equivalenza del Lemma T con costante `A`. -/
def TEquiv {d : ℕ} (A : ℕ) (p q : Fin d → ℕ) : Prop :=
  (∀ i, p i % 5 = q i % 5) ∧ (∀ i, ∀ c ≤ A + 1, (c ≤ p i ↔ c ≤ q i)) ∧
    (∀ i j, ∀ c ≤ A + 1, (p i + c ≤ p j ↔ q i + c ≤ q j))

theorem TEquiv.refl {d : ℕ} (A : ℕ) (p : Fin d → ℕ) : TEquiv A p p :=
  ⟨fun _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

theorem TEquiv.trans {d : ℕ} {A : ℕ} {p q r : Fin d → ℕ} (h1 : TEquiv A p q) (h2 : TEquiv A q r) :
    TEquiv A p r :=
  ⟨fun i => (h1.1 i).trans (h2.1 i), fun i c hc => (h1.2.1 i c hc).trans (h2.2.1 i c hc),
    fun i j c hc => (h1.2.2 i j c hc).trans (h2.2.2 i j c hc)⟩

/-- Un salto: un valore `θ` raggiunto, con tutti i valori più piccoli (e lo 0) almeno `A + 6` sotto. -/
theorem gap_exists {d : ℕ} (A : ℕ) (p : Fin d → ℕ) (i0 : Fin d) (hbig : d * (A + 5) < p i0) :
    ∃ θ, A + 6 ≤ θ ∧ (∃ i, θ ≤ p i) ∧ ∀ i, p i < θ → p i + (A + 6) ≤ θ := by
  classical
  set S : Finset ℕ := insert 0 (Finset.univ.image p) with hS
  by_contra hno
  have step : ∀ v ∈ S, 0 < v → ∃ u ∈ S, u < v ∧ v ≤ u + (A + 5) := by
    intro v hv hv0
    by_contra hn
    push Not at hn
    apply hno
    have hvp : ∃ i, p i = v := by
      rcases Finset.mem_insert.mp hv with h | h
      · omega
      · simpa using h
    obtain ⟨iv, hiv⟩ := hvp
    refine ⟨v, ?_, ⟨iv, hiv.ge⟩, fun i hi => ?_⟩
    · have := hn 0 (Finset.mem_insert_self _ _) hv0; omega
    · have := hn (p i) (Finset.mem_insert_of_mem (by simp)) hi; omega
  have bound : ∀ v, v ∈ S → v ≤ (S.filter (· < v)).card * (A + 5) := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro hv
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · omega
      obtain ⟨u, hu, hlt, hle⟩ := step v hv h0
      have h1 := ih u hlt hu
      have hsub : insert u (S.filter (· < u)) ⊆ S.filter (· < v) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hu, hlt]
        · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp)] at hcard
      nlinarith
  have hmem : p i0 ∈ S := by rw [hS]; exact Finset.mem_insert_of_mem (by simp)
  have hv := bound (p i0) hmem
  have hsub : S.filter (· < p i0) ⊆ S.erase (p i0) := by
    intro x hx; simp only [Finset.mem_filter] at hx; exact Finset.mem_erase.mpr ⟨by omega, hx.1⟩
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at hc1
  have hc2 : S.card ≤ d + 1 := by
    rw [hS]
    calc (insert 0 (Finset.univ.image p)).card ≤ (Finset.univ.image p).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin d)).card + 1 := by gcongr; exact Finset.card_image_le
      _ = d + 1 := by simp
  have : (S.filter (· < p i0)).card ≤ d := by omega
  have : (S.filter (· < p i0)).card * (A + 5) ≤ d * (A + 5) := Nat.mul_le_mul_right _ this
  omega

/-- Un passo: togliere 5 a ogni coordinata sopra il salto conserva l'equivalenza. -/
theorem shift_equiv {d : ℕ} (A : ℕ) (p : Fin d → ℕ) (θ : ℕ) (hθ : A + 6 ≤ θ)
    (hgap : ∀ i, p i < θ → p i + (A + 6) ≤ θ) :
    TEquiv A p (fun i => if θ ≤ p i then p i - 5 else p i) := by
  refine ⟨fun i => ?_, fun i c hc => ?_, fun i j c hc => ?_⟩
  · dsimp only; split <;> omega
  · dsimp only; split <;> omega
  · dsimp only
    have gi := hgap i; have gj := hgap j
    split <;> split <;> omega

/-- **Lemma T** (formale). -/
theorem lemmaT {d : ℕ} (A : ℕ) (p : Fin d → ℕ) : ∃ q, TEquiv A p q ∧ ∀ i, q i ≤ d * (A + 5) := by
  induction h : (Finset.univ.sum p) using Nat.strong_induction_on generalizing p with
  | _ s ih =>
    by_cases hall : ∀ i, p i ≤ d * (A + 5)
    · exact ⟨p, TEquiv.refl A p, hall⟩
    push Not at hall
    obtain ⟨i0, hi0⟩ := hall
    obtain ⟨θ, hθ, ⟨i1, hi1⟩, hgap⟩ := gap_exists A p i0 hi0
    let q : Fin d → ℕ := fun i => if θ ≤ p i then p i - 5 else p i
    have hq : ∀ i, q i = if θ ≤ p i then p i - 5 else p i := fun i => rfl
    have hlt : Finset.univ.sum q < s := by
      rw [← h]
      apply Finset.sum_lt_sum
      · intro i _; split <;> omega
      · exact ⟨i1, Finset.mem_univ _, by split <;> omega⟩
    obtain ⟨r, hr, hb⟩ := ih _ hlt q rfl
    exact ⟨r, (shift_equiv A p θ hθ hgap).trans hr, hb⟩

end Crank
