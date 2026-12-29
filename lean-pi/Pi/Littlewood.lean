import Pi.Abacus
/-! # Littlewood's decomposition: a partition is its 5-core and its 5-quotient

With `5m ≥ ℓ(λ)` beads the β-set `B` of `λ` splits along the five runners: runner `a` carries the beads
`a + 5j`, `j ∈ J_a`. The 5-quotient `λ_a` is the partition with β-set `J_a` (`#J_a` beads), the 5-core is the partition
whose β-set has the same number of beads on every runner, pushed up (`flushOf B`). We prove that
`λ ↦ (core λ, (λ_a)_a)` is a bijection from all partitions onto (5-cores) × (partitions)⁵ (`littlewood_bijective`,
`littlewoodEquiv`), with `|λ| = |core λ| + 5 Σ_a |λ_a|` (`card_eq_core_add_quot`), and that neither the core nor the
quotient depends on the number `5m ≥ ℓ` of beads (`core_eq`, `quot_eq`; the article reads them with `B = 5⌈ℓ/5⌉`). -/
namespace Abacus

open Finset YoungDiagram

variable {μ : YoungDiagram} {r : ℕ}

/-! ## The partition of a β-set -/

/-- The partition whose β-set with `#B` beads is `B` (`exists_of_finset`; unique by `eq_of_betaSet`). -/
noncomputable def ofBeta (B : Finset ℕ) : YoungDiagram := Classical.choose (exists_of_finset B rfl)

lemma ofBeta_colLen (B : Finset ℕ) : (ofBeta B).colLen 0 ≤ B.card :=
  (Classical.choose_spec (exists_of_finset B rfl)).1

lemma betaSet_ofBeta (B : Finset ℕ) : betaSet (ofBeta B) B.card = B :=
  (Classical.choose_spec (exists_of_finset B rfl)).2

lemma ofBeta_betaSet (hr : μ.colLen 0 ≤ r) : ofBeta (betaSet μ r) = μ := by
  have h1 := betaSet_ofBeta (betaSet μ r)
  have h2 := ofBeta_colLen (betaSet μ r)
  rw [card_betaSet] at h1 h2
  exact eq_of_betaSet h2 hr h1

lemma betaSet_succ (hr : μ.colLen 0 ≤ r) : betaSet μ (r + 1) = insert 0 ((betaSet μ r).image (· + 1)) := by
  ext x
  rw [mem_insert, mem_image, mem_betaSet]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < r
    · right; exact ⟨beta μ r i, mem_betaSet.2 ⟨i, h, rfl⟩, by unfold beta; omega⟩
    · left; have := rowLen_eq_zero (μ := μ) (i := i) (by omega); unfold beta; omega
  · rintro (h | ⟨b, hb, rfl⟩)
    · refine ⟨r, by omega, ?_⟩
      have := rowLen_eq_zero (μ := μ) (i := r) hr; unfold beta; omega
    · obtain ⟨i, hi, rfl⟩ := mem_betaSet.1 hb
      exact ⟨i, by omega, by unfold beta; omega⟩

/-- Adding a bead at `0` and pushing the others down does not change the partition. -/
lemma ofBeta_shift (J : Finset ℕ) : ofBeta (insert 0 (J.image (· + 1))) = ofBeta J := by
  have h1 := ofBeta_colLen J
  have h2 := betaSet_ofBeta J
  calc ofBeta (insert 0 (J.image (· + 1))) = ofBeta (betaSet (ofBeta J) (J.card + 1)) := by
        rw [betaSet_succ h1, h2]
    _ = ofBeta J := ofBeta_betaSet (by omega)

/-! ## Runners: quotient sets and the flush set -/

/-- The positions `j` of the beads `a + 5j` on runner `a`. -/
def quotSet (B : Finset ℕ) (a : ℕ) : Finset ℕ := (B.filter (fun b => b % 5 = a)).image (· / 5)

lemma mem_quotSet {B : Finset ℕ} {a : ℕ} (ha : a < 5) (j : ℕ) : j ∈ quotSet B a ↔ a + 5 * j ∈ B := by
  rw [quotSet, mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [mem_filter] at hb
    rw [show a + 5 * (b / 5) = b by omega]; exact hb.1
  · intro h
    exact ⟨a + 5 * j, mem_filter.2 ⟨h, by omega⟩, by omega⟩

lemma mem_iff_quotSet (B : Finset ℕ) (b : ℕ) : b ∈ B ↔ b / 5 ∈ quotSet B (b % 5) := by
  rw [mem_quotSet (Nat.mod_lt b (by norm_num)), Nat.mod_add_div]

lemma card_quotSet (B : Finset ℕ) (a : ℕ) : (quotSet B a).card = runner B a := by
  rw [quotSet, runner]
  apply card_image_of_injOn
  intro x hx y hy hxy
  simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
  have h' : x / 5 = y / 5 := hxy
  omega

lemma filter_eq_quot (B : Finset ℕ) {a : ℕ} (ha : a < 5) :
    B.filter (fun b => b % 5 = a) = (quotSet B a).image (fun j => a + 5 * j) := by
  ext b
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hb, hba⟩
    exact ⟨b / 5, (mem_quotSet ha _).2 (by rwa [show a + 5 * (b / 5) = b by omega]), by omega⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(mem_quotSet ha j).1 hj, by omega⟩

lemma sum_eq_quot (B : Finset ℕ) :
    ∑ b ∈ B, b = ∑ a ∈ range 5, (a * runner B a + 5 * ∑ j ∈ quotSet B a, j) := by
  rw [← sum_fiberwise_of_maps_to (g := fun b => b % 5) (t := range 5)
    (fun b _ => mem_coe.2 (mem_range.2 (Nat.mod_lt b (by norm_num))))]
  refine sum_congr rfl (fun a ha => ?_)
  rw [mem_range] at ha
  rw [filter_eq_quot B ha, sum_image (fun x _ y _ h => by have h' : a + 5 * x = a + 5 * y := h; omega),
    sum_add_distrib, sum_const, card_quotSet, smul_eq_mul, ← mul_sum, mul_comm (runner B a) a]

lemma runner_le_card (B : Finset ℕ) (a : ℕ) : runner B a ≤ B.card := card_le_card (filter_subset _ _)

/-- The flush β-set with the same number of beads on every runner as `B`. -/
def flushOf (B : Finset ℕ) : Finset ℕ :=
  (range (5 * (B.card + 1))).filter (fun b => b / 5 < runner B (b % 5))

lemma mem_flushOf {B : Finset ℕ} (b : ℕ) : b ∈ flushOf B ↔ b / 5 < runner B (b % 5) := by
  rw [flushOf, mem_filter, mem_range]
  have := runner_le_card B (b % 5)
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

lemma flush_flushOf (B : Finset ℕ) : Flush 5 (flushOf B) := by
  intro b hb h5
  rw [mem_flushOf] at hb ⊢
  rw [show (b - 5) % 5 = b % 5 by omega]
  omega

lemma quotSet_flushOf (B : Finset ℕ) {a : ℕ} (ha : a < 5) : quotSet (flushOf B) a = range (runner B a) := by
  ext j
  rw [mem_quotSet ha, mem_flushOf, mem_range, show (a + 5 * j) % 5 = a by omega,
    show (a + 5 * j) / 5 = j by omega]

lemma runner_flushOf (B : Finset ℕ) {a : ℕ} (ha : a < 5) : runner (flushOf B) a = runner B a := by
  rw [← card_quotSet, quotSet_flushOf B ha, card_range]

lemma card_flushOf (B : Finset ℕ) : (flushOf B).card = B.card := by
  rw [card_eq_runners, card_eq_runners B]
  exact sum_congr rfl (fun a ha => runner_flushOf B (mem_range.1 ha))

lemma flushOf_congr {B B' : Finset ℕ} (h : ∀ a < 5, runner B a = runner B' a) : flushOf B = flushOf B' := by
  ext b
  rw [mem_flushOf, mem_flushOf, h _ (Nat.mod_lt b (by norm_num))]

lemma flushOf_flush {B : Finset ℕ} (hB : Flush 5 B) : flushOf B = B := by
  ext b
  rw [mem_flushOf, flush_mem_iff' hB]

/-! ## Core and quotient -/

/-- The 5-core, read with `5 ℓ(λ)` beads (`core_eq`: any `5m ≥ ℓ`). -/
noncomputable def core (μ : YoungDiagram) : YoungDiagram := ofBeta (flushOf (betaSet μ (5 * μ.colLen 0)))

/-- The 5-quotient, component `a` read on runner `a` (`quot_eq`: any `5m ≥ ℓ`). -/
noncomputable def quot (μ : YoungDiagram) (a : Fin 5) : YoungDiagram :=
  ofBeta (quotSet (betaSet μ (5 * μ.colLen 0)) a)

lemma isCore_ofBeta_flushOf (μ : YoungDiagram) (m : ℕ) : IsCore 5 (ofBeta (flushOf (betaSet μ (5 * m)))) := by
  have h1 := ofBeta_colLen (flushOf (betaSet μ (5 * m)))
  have h2 := betaSet_ofBeta (flushOf (betaSet μ (5 * m)))
  rw [(isCore_iff_flush h1 (by norm_num)), h2]
  exact flush_flushOf _

lemma Phi_ofBeta_flushOf {m : ℕ} :
    Phi (ofBeta (flushOf (betaSet μ (5 * m)))) = ⟨charge μ m 1, charge μ m 2, charge μ m 3, charge μ m 4⟩ := by
  have h1 := ofBeta_colLen (flushOf (betaSet μ (5 * m)))
  have h2 := betaSet_ofBeta (flushOf (betaSet μ (5 * m)))
  rw [card_flushOf, card_betaSet] at h1 h2
  rw [Phi_charge h1]
  simp only [charge, h2, runner_flushOf _ (by norm_num : 1 < 5), runner_flushOf _ (by norm_num : 2 < 5),
    runner_flushOf _ (by norm_num : 3 < 5), runner_flushOf _ (by norm_num : 4 < 5)]

theorem isCore_core (μ : YoungDiagram) : IsCore 5 (core μ) := isCore_ofBeta_flushOf μ _

/-- The core does not depend on the number `5m ≥ ℓ` of beads. -/
theorem core_eq {m : ℕ} (hr : μ.colLen 0 ≤ 5 * m) : core μ = ofBeta (flushOf (betaSet μ (5 * m))) := by
  apply Phi_injective (isCore_core μ) (isCore_ofBeta_flushOf μ m)
  rw [core, Phi_ofBeta_flushOf, Phi_ofBeta_flushOf, ← Phi_charge (by omega), ← Phi_charge hr]

/-- The charges of the core are those of `λ`. -/
theorem Phi_core (μ : YoungDiagram) : Phi (core μ) = Phi μ := by
  rw [core, Phi_ofBeta_flushOf, ← Phi_charge (by omega)]

lemma quotSet_add5 (hr : μ.colLen 0 ≤ r) {a : ℕ} (ha : a < 5) :
    quotSet (betaSet μ (r + 5)) a = insert 0 ((quotSet (betaSet μ r) a).image (· + 1)) := by
  ext j
  rw [mem_quotSet ha, betaSet_add5 hr, mem_insert, mem_image, mem_union, mem_range, mem_image]
  constructor
  · rintro (h | ⟨b, hb, hbe⟩)
    · left; omega
    · right
      refine ⟨j - 1, (mem_quotSet ha _).2 ?_, by omega⟩
      rwa [show a + 5 * (j - 1) = b by omega]
  · rintro (h | ⟨i, hi, rfl⟩)
    · left; omega
    · right
      exact ⟨a + 5 * i, (mem_quotSet ha i).1 hi, by omega⟩

lemma quot_succ {m : ℕ} (hr : μ.colLen 0 ≤ 5 * m) {a : ℕ} (ha : a < 5) :
    ofBeta (quotSet (betaSet μ (5 * (m + 1))) a) = ofBeta (quotSet (betaSet μ (5 * m)) a) := by
  rw [show 5 * (m + 1) = 5 * m + 5 by ring, quotSet_add5 hr ha, ofBeta_shift]

lemma quot_le {m m' : ℕ} (hr : μ.colLen 0 ≤ 5 * m) (hm : m ≤ m') {a : ℕ} (ha : a < 5) :
    ofBeta (quotSet (betaSet μ (5 * m')) a) = ofBeta (quotSet (betaSet μ (5 * m)) a) := by
  induction m', hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [quot_succ (by omega) ha, ih]

/-- The quotient does not depend on the number `5m ≥ ℓ` of beads. -/
theorem quot_eq {m : ℕ} (hr : μ.colLen 0 ≤ 5 * m) (a : Fin 5) :
    quot μ a = ofBeta (quotSet (betaSet μ (5 * m)) a) := by
  have h0 : μ.colLen 0 ≤ 5 * μ.colLen 0 := by omega
  rw [quot, ← quot_le h0 (le_max_left _ m) a.isLt, ← quot_le hr (le_max_right _ m) a.isLt]

/-! ## Size -/

/-- `|λ| = |core λ| + 5 Σ_a |λ_a|`. -/
theorem card_eq_core_add_quot (μ : YoungDiagram) :
    μ.card = (core μ).card + 5 * ∑ a : Fin 5, (quot μ a).card := by
  obtain ⟨m, hm⟩ : ∃ m, m = μ.colLen 0 := ⟨_, rfl⟩
  have hr : μ.colLen 0 ≤ 5 * m := by omega
  set B := betaSet μ (5 * m) with hB
  have hcore : ∑ b ∈ flushOf B, b = (core μ).card + ∑ i ∈ range (5 * m), i := by
    have h1 := ofBeta_colLen (flushOf B)
    have h2 := betaSet_ofBeta (flushOf B)
    rw [card_flushOf, hB, card_betaSet] at h1 h2
    rw [core, ← hm, ← sum_betaSet h1, h2]
  have hq : ∀ a < 5, ∑ j ∈ quotSet B a, j = (ofBeta (quotSet B a)).card + ∑ i ∈ range (runner B a), i := by
    intro a _
    have h1 := ofBeta_colLen (quotSet B a)
    have h2 := betaSet_ofBeta (quotSet B a)
    rw [card_quotSet] at h1 h2
    rw [← sum_betaSet h1, h2]
  have hμ := sum_betaSet hr
  rw [← hB, sum_eq_quot B] at hμ
  rw [sum_eq_quot (flushOf B)] at hcore
  have hfq : ∀ a < 5, ∑ j ∈ quotSet (flushOf B) a, j = ∑ i ∈ range (runner B a), i :=
    fun a ha => by rw [quotSet_flushOf B ha]
  have hquot : ∀ a : Fin 5, quot μ a = ofBeta (quotSet B a) := fun a => by rw [quot, ← hm]
  simp only [Fin.sum_univ_five, hquot]
  simp only [sum_range_succ, sum_range_zero] at hμ hcore
  rw [runner_flushOf B (by norm_num : 0 < 5), runner_flushOf B (by norm_num : 1 < 5),
    runner_flushOf B (by norm_num : 2 < 5), runner_flushOf B (by norm_num : 3 < 5),
    runner_flushOf B (by norm_num : 4 < 5), hfq 0 (by norm_num), hfq 1 (by norm_num), hfq 2 (by norm_num),
    hfq 3 (by norm_num), hfq 4 (by norm_num)] at hcore
  rw [hq 0 (by norm_num), hq 1 (by norm_num), hq 2 (by norm_num), hq 3 (by norm_num), hq 4 (by norm_num)] at hμ
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num at hμ hcore ⊢
  omega

/-! ## The bijection -/

lemma runner_shift {m d : ℕ} (hr : μ.colLen 0 ≤ 5 * m) {a : ℕ} (ha : a < 5) :
    runner (betaSet μ (5 * (m + d))) a = runner (betaSet μ (5 * m)) a + d := by
  have := charge_le hr (Nat.le_add_right m d) ha
  unfold charge at this
  push_cast at this
  omega

theorem littlewood_injective {ν : YoungDiagram} (hc : core μ = core ν) (hq : ∀ a, quot μ a = quot ν a) :
    μ = ν := by
  obtain ⟨M, hM⟩ : ∃ M, M = max (μ.colLen 0) (ν.colLen 0) := ⟨_, rfl⟩
  have h1 : μ.colLen 0 ≤ 5 * M := by omega
  have h2 : ν.colLen 0 ≤ 5 * M := by omega
  have hP : Phi μ = Phi ν := by rw [← Phi_core μ, ← Phi_core ν, hc]
  rw [Phi_charge h1, Phi_charge h2] at hP
  simp only [Pi.C4.mk.injEq] at hP
  obtain ⟨e1, e2, e3, e4⟩ := hP
  have s1 := sum_charge (μ := μ) M
  have s2 := sum_charge (μ := ν) M
  have e0 : charge μ M 0 = charge ν M 0 := by linarith
  have hrun : ∀ a < 5, runner (betaSet μ (5 * M)) a = runner (betaSet ν (5 * M)) a := by
    intro a ha
    unfold charge at e0 e1 e2 e3 e4
    interval_cases a <;> omega
  have hJ : ∀ a < 5, quotSet (betaSet μ (5 * M)) a = quotSet (betaSet ν (5 * M)) a := by
    intro a ha
    have qa := hq ⟨a, ha⟩
    rw [quot_eq h1, quot_eq h2] at qa
    have bμ := betaSet_ofBeta (quotSet (betaSet μ (5 * M)) a)
    have bν := betaSet_ofBeta (quotSet (betaSet ν (5 * M)) a)
    rw [card_quotSet] at bμ bν
    simp only at qa
    rw [← bμ, ← bν, qa, hrun a ha]
  apply eq_of_betaSet h1 h2
  ext b
  rw [mem_iff_quotSet, mem_iff_quotSet (betaSet ν _), hJ _ (Nat.mod_lt b (by norm_num))]

theorem littlewood_surjective {κ : YoungDiagram} (hκ : IsCore 5 κ) (q : Fin 5 → YoungDiagram) :
    ∃ μ, core μ = κ ∧ ∀ a, quot μ a = q a := by
  set d := ∑ a : Fin 5, (q a).colLen 0
  set m := κ.colLen 0 + d
  have hκr : κ.colLen 0 ≤ 5 * m := by omega
  let k : ℕ → ℕ := fun a => runner (betaSet κ (5 * m)) a
  have hk : ∀ a < 5, d ≤ k a := fun a ha => by
    have := runner_shift (μ := κ) (m := κ.colLen 0) (d := d) (by omega) ha
    simp only [k, m]; omega
  let q' : ℕ → YoungDiagram := fun a => if h : a < 5 then q ⟨a, h⟩ else ⊥
  have hq'col : ∀ a < 5, (q' a).colLen 0 ≤ k a := fun a ha => by
    have hle : (q ⟨a, ha⟩).colLen 0 ≤ d :=
      single_le_sum (f := fun b : Fin 5 => (q b).colLen 0) (fun _ _ => Nat.zero_le _) (mem_univ _)
    simp only [q', dite_eq_left ha]
    exact hle.trans (hk a ha)
  let B : Finset ℕ := (range 5).biUnion (fun a => (betaSet (q' a) (k a)).image (fun j => a + 5 * j))
  have memB : ∀ a < 5, ∀ j, a + 5 * j ∈ B ↔ j ∈ betaSet (q' a) (k a) := by
    intro a ha j
    simp only [B, mem_biUnion, mem_range, mem_image]
    constructor
    · rintro ⟨a', ha', j', hj', he⟩
      obtain ⟨rfl, rfl⟩ : a' = a ∧ j' = j := by omega
      exact hj'
    · intro hj
      exact ⟨a, ha, j, hj, rfl⟩
  have hJ : ∀ a < 5, quotSet B a = betaSet (q' a) (k a) := by
    intro a ha
    ext j
    rw [mem_quotSet ha, memB a ha]
  have hrunB : ∀ a < 5, runner B a = k a := by
    intro a ha
    rw [← card_quotSet, hJ a ha, card_betaSet]
  have hcard : B.card = 5 * m := by
    rw [card_eq_runners, ← card_betaSet (μ := κ) (r := 5 * m), card_eq_runners (betaSet κ (5 * m))]
    exact sum_congr rfl (fun a ha => hrunB a (mem_range.1 ha))
  have hμc := ofBeta_colLen B
  have hμB := betaSet_ofBeta B
  rw [hcard] at hμc hμB
  refine ⟨ofBeta B, ?_, ?_⟩
  · have hfl : Flush 5 (betaSet κ (5 * m)) := (isCore_iff_flush hκr (by norm_num)).1 hκ
    rw [core_eq hμc, hμB, flushOf_congr (B' := betaSet κ (5 * m)) hrunB, flushOf_flush hfl,
      ofBeta_betaSet hκr]
  · intro a
    rw [quot_eq hμc, hμB, hJ a a.isLt, ofBeta_betaSet (hq'col a a.isLt)]
    simp only [q', dite_eq_left a.isLt]

/-- **Littlewood's decomposition.** `λ ↦ (5-core, 5-quotient)` is a bijection from all partitions onto
(5-cores) × (partitions)⁵, with `|λ| = |core λ| + 5 Σ_a |λ_a|` (`card_eq_core_add_quot`). -/
theorem littlewood_bijective :
    Function.Bijective (fun μ : YoungDiagram => ((⟨core μ, isCore_core μ⟩ : {κ // IsCore 5 κ}), quot μ)) := by
  constructor
  · intro μ ν h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact littlewood_injective h.1 (fun a => congrFun h.2 a)
  · rintro ⟨⟨κ, hκ⟩, q⟩
    obtain ⟨μ, h1, h2⟩ := littlewood_surjective hκ q
    exact ⟨μ, by simp only [Prod.mk.injEq, Subtype.mk.injEq]; exact ⟨h1, funext h2⟩⟩

noncomputable def littlewoodEquiv : YoungDiagram ≃ {κ // IsCore 5 κ} × (Fin 5 → YoungDiagram) :=
  Equiv.ofBijective _ littlewood_bijective

end Abacus
