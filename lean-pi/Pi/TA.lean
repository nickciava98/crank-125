import Pi.Diag
/-! # The statistic `t_A` on `A₀`, part with at least two part sizes

Item 5(a) of the README list. On `A₀ = SetA N 0` (pairs `(κ', Q)`), write `Q = T + π` (`Pi/Diag.lean`). When `T` has at
least two part sizes, `σ₁` of Lemma `lem:free` acts on `T` and is lifted to `A₀` keeping `κ'` and `π` (`liftS`); the
statistic of Remark `rem:C125rule` is `freeStat` of `T` (`statFree`), and its five fibres on this part of `A₀` are in
bijection (`freeFibreA`). -/
namespace TA

open Finset Abacus Diag

variable {N : ℕ}

lemma ne_of_two {S : Finset ℕ} (h : 2 ≤ S.card) : S.Nonempty := card_pos.1 (by omega)

/-- `σ₁` for the part sizes `S`. -/
noncomputable def sig (S : Finset ℕ) (h : 2 ≤ S.card) : Free.Tup → Free.Tup := Free.sigma S (S.min' (ne_of_two h))

lemma tsize_A (x : SetA N 0) : x.1.1.card + tsize x.1.2 = N := x.2.2.1

lemma ndvd_A (x : SetA N 0) : ¬ 5 ∣ tsize x.1.2 := x.2.2.2.1

lemma wsum_A (x : SetA N 0) : ((wsum x.1.2 : ℤ) : ZMod 5) = 0 := x.2.2.2.2

lemma mem_X (x : SetA N 0) (h : 2 ≤ (supp x.1.2).card) : tup x.1.2 ∈ Free.X (supp x.1.2) :=
  tup_mem_X h (ndvd_A x) (wsum_A x)

lemma piM_pos (Q : Fin 5 → YoungDiagram) : ∀ x ∈ piM Q, 0 < x := fun _ hx => pos_of_mem_piM hx

/-- `σ₁` on a 5-tuple with at least two part sizes in `T` (identity otherwise). -/
noncomputable def liftQ (Q : Fin 5 → YoungDiagram) : Fin 5 → YoungDiagram :=
  if h : 2 ≤ (supp Q).card then rebuild (supp Q) (sig _ h (tup Q)) (piM Q) else Q

lemma liftQ_pos {Q : Fin 5 → YoungDiagram} (h : 2 ≤ (supp Q).card) :
    liftQ Q = rebuild (supp Q) (sig _ h (tup Q)) (piM Q) := by
  rw [liftQ, dif_pos h]

lemma liftQ_props {Q : Fin 5 → YoungDiagram} (h5 : ¬ 5 ∣ tsize Q) (hw : ((wsum Q : ℤ) : ZMod 5) = 0) :
    tsize (liftQ Q) = tsize Q ∧ ((wsum (liftQ Q) : ℤ) : ZMod 5) = 0 := by
  by_cases h : 2 ≤ (supp Q).card
  · have hX := tup_mem_X h h5 hw
    have hX' : sig _ h (tup Q) ∈ Free.X (supp Q) := Free.sigma_mem _ hX
    rw [liftQ_pos h, wsum_rebuild (W_of_X hX') (piM_pos Q), tsize_rebuild (W_of_X hX') (piM_pos Q)]
    refine ⟨?_, Free.wsum_sigma _ _ _ hX.2.2.2.2.1⟩
    rw [sig, Free.size_sigma, tsize_eq Q]
  · rw [liftQ, dif_neg h]
    exact ⟨rfl, hw⟩

lemma liftQ_A (x : SetA N 0) : tsize (liftQ x.1.2) = tsize x.1.2 ∧ ((wsum (liftQ x.1.2) : ℤ) : ZMod 5) = 0 :=
  liftQ_props (ndvd_A x) (wsum_A x)

/-- `σ₁` lifted to `A₀`: `κ'` and `π` are kept, `T ↦ σ₁ T`; the identity on the rest of `A₀`. -/
noncomputable def liftS (x : SetA N 0) : SetA N 0 :=
  ⟨(x.1.1, liftQ x.1.2), x.2.1,
    by change x.1.1.card + tsize (liftQ x.1.2) = N; rw [(liftQ_A x).1]; exact tsize_A x,
    by change ¬ 5 ∣ tsize (liftQ x.1.2); rw [(liftQ_A x).1]; exact ndvd_A x,
    (liftQ_A x).2⟩

section lift
variable {x : SetA N 0}

lemma liftS_fst (x : SetA N 0) : (liftS x).1.1 = x.1.1 := rfl

lemma liftS_snd (x : SetA N 0) : (liftS x).1.2 = liftQ x.1.2 := rfl

lemma liftS_props (h : 2 ≤ (supp x.1.2).card) :
    piM (liftS x).1.2 = piM x.1.2 ∧ supp (liftS x).1.2 = supp x.1.2 ∧
      tup (liftS x).1.2 = sig _ h (tup x.1.2) := by
  have hX' : sig _ h (tup x.1.2) ∈ Free.X (supp x.1.2) := Free.sigma_mem _ (mem_X x h)
  rw [liftS_snd, liftQ_pos h]
  exact ⟨piM_rebuild (W_of_X hX') (piM_pos _), supp_rebuild (W_of_X hX') (piM_pos _), tup_rebuild (W_of_X hX') (piM_pos _)⟩

lemma iter_props (h : 2 ≤ (supp x.1.2).card) (r : ℕ) :
    (liftS^[r] x).1.1 = x.1.1 ∧ piM (liftS^[r] x).1.2 = piM x.1.2 ∧ supp (liftS^[r] x).1.2 = supp x.1.2 ∧
      tup (liftS^[r] x).1.2 = (sig _ h)^[r] (tup x.1.2) := by
  induction r with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hr : 2 ≤ (supp (liftS^[r] x).1.2).card := by rw [h3]; exact h
    obtain ⟨p1, p2, p3⟩ := liftS_props hr
    rw [Function.iterate_succ_apply', liftS_fst, h1, p1, h2, p2, h3, p3, Function.iterate_succ_apply']
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [← h4]
    congr 1

lemma eq_of_props {y z : SetA N 0} (h1 : y.1.1 = z.1.1) (h2 : piM y.1.2 = piM z.1.2) (h3 : tup y.1.2 = tup z.1.2) :
    y = z := Subtype.ext (Prod.ext h1 (eq_of_tup h2 h3))

end lift

/-- The key: the article's order on `T`. -/
def keyA (x : SetA N 0) : List (List ℕ) := Free.key (supp x.1.2) (tup x.1.2)

/-- The part of `A₀` with at least two part sizes. -/
def XA (N : ℕ) : Set (SetA N 0) := {x | 2 ≤ (supp x.1.2).card}

theorem free_liftS : OrbitStat.Free (liftS (N := N)) keyA (XA N) where
  maps x hx := by
    change 2 ≤ (supp (liftS x).1.2).card
    rw [(liftS_props hx).2.1]; exact hx
  five x hx := by
    obtain ⟨h1, h2, -, h4⟩ := iter_props hx 5
    refine eq_of_props h1 h2 ?_
    rw [h4]
    exact Free.sigma_pow_five _ (mem_X x hx)
  free x hx r h0 h5 hfix := by
    obtain ⟨-, -, -, h4⟩ := iter_props hx r
    rw [hfix] at h4
    exact Free.sigma_pow_ne _ (mem_X x hx) (by omega) h4.symm
  inj x hx i j hk := by
    obtain ⟨a1, a2, a3, a4⟩ := iter_props hx i
    obtain ⟨b1, b2, b3, b4⟩ := iter_props hx j
    unfold keyA at hk
    rw [a3, a4, b3, b4] at hk
    have := Free.key_injOn _ (Free.sigma_iter_mem _ (mem_X x hx) i) (Free.sigma_iter_mem _ (mem_X x hx) j) hk
    refine eq_of_props (a1.trans b1.symm) (a2.trans b2.symm) ?_
    rw [a4, b4]; exact this

/-- **`t_A` on the part with at least two part sizes**: the statistic of `σ₁` on `T` (Remark `rem:C125rule`). -/
noncomputable def statFree (x : SetA N 0) : ZMod 5 :=
  if h : 2 ≤ (supp x.1.2).card then Free.freeStat (supp x.1.2) (ne_of_two h) (tup x.1.2) else 0

lemma statFree_orb {x : SetA N 0} (hx : x ∈ XA N) : statFree x = OrbitStat.orbStat liftS keyA x := by
  unfold statFree
  split_ifs with h
  swap
  · exact absurd hx h
  rw [Free.freeStat]
  refine OrbitStat.orbStat_congr fun r => ?_
  obtain ⟨-, -, h3, h4⟩ := iter_props hx r
  rw [keyA, h3, h4]; rfl

/-- **The five fibres of `t_A` on the part of `A₀` with at least two part sizes are in bijection.** -/
noncomputable def freeFibreA (v w : ZMod 5) :
    {x : SetA N 0 // x ∈ XA N ∧ statFree x = v} ≃ {x : SetA N 0 // x ∈ XA N ∧ statFree x = w} :=
  (Equiv.subtypeEquivRight (fun x => and_congr_right fun hx => by rw [statFree_orb hx])).trans
    ((OrbitStat.fibreEquiv free_liftS v w).trans
      (Equiv.subtypeEquivRight (fun x => and_congr_right fun hx => by rw [statFree_orb hx])))

end TA
