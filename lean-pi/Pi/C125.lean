import Pi.TAR
/-! # Theorem C125 in Lean: a crank modulo 125 for `p(25K + 24)`, `K ≡ 2, 3, 4 (mod 5)`

Items 5(a), 5(c) and 5(e) of the README list. `tA` is the statistic of Remark `rem:C125rule` on `A₀` (rotation statistic
of `σ₁` when `T` has at least two part sizes, `L = αQ(c(κ')) + jQ(m)` otherwise); `card_tA`: its five fibres on `A₀`
have the same number of elements. With Proposition D(a) and the statistic `t_B` of Proposition B (`fibreEquivB`)
every class (Garvan cell `(a, b)`, `T = v`) has the same number of elements (`card_class`), and with Mathlib's
partitions: `crank125` takes each of its `125` values on exactly `p(n)/125` partitions of `n = 25K + 24`
(`C125`). -/
namespace TA

open Finset Abacus Diag Pi

lemma finite_le (N : ℕ) : Set.Finite {μ : YoungDiagram | μ.card ≤ N} := by
  have e : {μ : YoungDiagram | μ.card ≤ N} = ⋃ n ∈ Finset.range (N + 1), {μ | μ.card = n} := by
    ext μ; simp [Nat.lt_succ_iff]
  rw [e]
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => ?_
  exact Set.finite_coe_iff.1 (Finite.of_equiv {μ : YoungDiagram // μ.card = n} (Equiv.refl _))

lemma card_le_tsize (Q : Fin 5 → YoungDiagram) (a : Fin 5) : (Q a).card ≤ tsize Q :=
  Finset.single_le_sum (f := fun a => (Q a).card) (fun _ _ => Nat.zero_le _) (mem_univ a)

lemma finite_bounded (N : ℕ) (P : YoungDiagram × (Fin 5 → YoungDiagram) → Prop)
    (h : ∀ p, P p → p.1.card + tsize p.2 ≤ N) : Finite {p // P p} := by
  have := (finite_le N).to_subtype
  refine Finite.of_injective (β := {μ : YoungDiagram | μ.card ≤ N} × (Fin 5 → {μ : YoungDiagram | μ.card ≤ N}))
    (fun x => (⟨x.1.1, ?_⟩, fun a => ⟨x.1.2 a, ?_⟩)) ?_
  · have := h x.1 x.2; change x.1.1.card ≤ N; omega
  · have := h x.1 x.2; have := card_le_tsize x.1.2 a; change (x.1.2 a).card ≤ N; omega
  · intro x y h
    simp only [Prod.mk.injEq, Subtype.mk.injEq, funext_iff] at h
    exact Subtype.ext (Prod.ext h.1 (funext h.2))

instance finite_SetA (N : ℕ) (b : ZMod 5) : Finite (SetA N b) :=
  finite_bounded N _ fun _ hp => hp.2.1.le

instance finite_SetB (M : ℕ) : Finite (SetB M) :=
  finite_bounded (5 * M) _ fun p hp => by have := hp.2.1; unfold tsize; omega

/-- **The statistic `t_A` on `A₀`** (Remark `rem:C125rule`, part `5 ∤ w`). -/
noncomputable def tA (α j : ZMod 5) {N : ℕ} (x : SetA N 0) : ZMod 5 :=
  if 2 ≤ (supp x.1.2).card then statFree x else statR α j x

open Classical in
/-- The fibre of `t_A` splits into the part with at least two part sizes and `R₁`. -/
noncomputable def splitA (α j v : ZMod 5) {N : ℕ} :
    {x : SetA N 0 // tA α j x = v} ≃
      {x : SetA N 0 // x ∈ XA N ∧ statFree x = v} ⊕ {x : SetA N 0 // ¬ 2 ≤ (supp x.1.2).card ∧ statR α j x = v} :=
  (Equiv.sumCompl (fun y : {x : SetA N 0 // tA α j x = v} => 2 ≤ (supp y.1.1.2).card)).symm.trans
    (Equiv.sumCongr
      ((Equiv.subtypeSubtypeEquivSubtypeInter (fun x => tA α j x = v) (fun x => 2 ≤ (supp x.1.2).card)).trans
        (Equiv.subtypeEquivRight fun x => by
          unfold tA XA
          constructor
          · rintro ⟨h1, h2⟩; rw [if_pos h2] at h1; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩
            exact ⟨by rw [if_pos (show 2 ≤ (supp x.1.2).card from h1)]; exact h2, h1⟩))
      ((Equiv.subtypeSubtypeEquivSubtypeInter (fun x => tA α j x = v) (fun x => ¬ 2 ≤ (supp x.1.2).card)).trans
        (Equiv.subtypeEquivRight fun x => by
          unfold tA
          constructor
          · rintro ⟨h1, h2⟩; rw [if_neg h2] at h1; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨by rw [if_neg h1]; exact h2, h1⟩)))

/-- **`t_A` is equidistributed on `A₀`**: for `α, j ≢ 0` and `K ≡ 2, 3, 4 (mod 5)` its five fibres on `A₀` of
`5K + 4` have the same number of elements. -/
theorem card_tA (α j : ZMod 5) (hα : α ≠ 0) (hj : j ≠ 0) (K : ℕ) (hK : K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4)
    (v w : ZMod 5) :
    Nat.card {x : SetA (5 * K + 4) 0 // tA α j x = v} = Nat.card {x : SetA (5 * K + 4) 0 // tA α j x = w} := by
  rw [Nat.card_congr (splitA α j v), Nat.card_congr (splitA α j w), Nat.card_sum, Nat.card_sum,
    Nat.card_congr (freeFibreA v w), card_rFibre, card_rFibre, card_modelSet, card_modelSet,
    model_equi α j hα hj K hK v w]

/-- **Every class of the crank modulo 125 has the same size**: for `n = 25K + 24`, `K ≡ 2, 3, 4 (mod 5)`, the
partitions of `n` in the Garvan cell `(a, b)` with `T = v` are equinumerous for all `(a, b, v)`. -/
theorem card_class (α j : ZMod 5) (hα : α ≠ 0) (hj : j ≠ 0) (K : ℕ) (hK : K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4)
    (a b v a' b' v' : ZMod 5) :
    Nat.card {μ : Cell (25 * K + 24) a b // statT K a b (tA α j) tB μ = v} =
      Nat.card {μ : Cell (25 * K + 24) a' b' // statT K a' b' (tA α j) tB μ = v'} := by
  rw [Nat.card_congr (fibreEquivB K hK a b (tA α j) v v), Nat.card_congr (fibreEquivB K hK a' b' (tA α j) v' v),
    Nat.card_sum, Nat.card_sum, card_tA α j hα hj K hK v v']

/-- **The crank modulo 125** on the partitions (Young diagrams) of `n = 25K + 24`: Garvan's cell `(a, b)` and the
third coordinate `T` of Theorem C125. -/
noncomputable def crank125 (α j : ZMod 5) (K : ℕ) (μ : {μ : YoungDiagram // μ.card = 25 * K + 24}) :
    ZMod 5 × ZMod 5 × ZMod 5 :=
  ((garvanCell μ.1).1, (garvanCell μ.1).2,
    statT K (garvanCell μ.1).1 (garvanCell μ.1).2 (tA α j) tB ⟨μ.1, μ.2, rfl⟩)

lemma statT_congr (K : ℕ) (tA' : SetA (5 * K + 4) 0 → ZMod 5) {a b a' b' : ZMod 5} (ha : a = a') (hb : b = b')
    (μ : YoungDiagram) (hμ : μ.card = 25 * K + 24) (h : garvanCell μ = (a, b)) (h' : garvanCell μ = (a', b')) :
    statT K a b tA' tB ⟨μ, hμ, h⟩ = statT K a' b' tA' tB ⟨μ, hμ, h'⟩ := by
  subst ha; subst hb; rfl

/-- The class `(a, b, v)` of `crank125` is the fibre `T = v` of the Garvan cell `(a, b)`. -/
noncomputable def classEquiv (α j : ZMod 5) (K : ℕ) (a b v : ZMod 5) :
    {μ : {μ : YoungDiagram // μ.card = 25 * K + 24} // crank125 α j K μ = (a, b, v)} ≃
      {μ : Cell (25 * K + 24) a b // statT K a b (tA α j) tB μ = v} where
  toFun μ := ⟨⟨μ.1.1, μ.1.2, by
      have h := μ.2; simp only [crank125, Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1⟩, by
      have h := μ.2; simp only [crank125, Prod.mk.injEq] at h
      exact (statT_congr K _ h.1 h.2.1 μ.1.1 μ.1.2 rfl (Prod.ext h.1 h.2.1)).symm.trans h.2.2⟩
  invFun μ := ⟨⟨μ.1.1, μ.1.2.1⟩, by
      have hc := μ.1.2.2
      simp only [crank125]
      rw [Prod.mk.injEq, Prod.mk.injEq]
      refine ⟨by rw [hc], by rw [hc], ?_⟩
      exact (statT_congr K _ (congrArg Prod.fst hc) (congrArg Prod.snd hc) μ.1.1 μ.1.2.1 rfl hc).trans μ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Theorem C125** (partitions): for `n = 25K + 24` with `K ≡ 2, 3, 4 (mod 5)`, that is `n ≡ 74, 99, 124 (mod 125)`,
and `α, j ≢ 0`, the statistic `crank125` takes each of its `125` values on exactly `p(n)/125` partitions of `n`. -/
theorem C125 (α j : ZMod 5) (hα : α ≠ 0) (hj : j ≠ 0) (K : ℕ) (hK : K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4)
    (c : ZMod 5 × ZMod 5 × ZMod 5) :
    125 * Nat.card {μ : {μ : YoungDiagram // μ.card = 25 * K + 24} // crank125 α j K μ = c} =
      Fintype.card (25 * K + 24).Partition := by
  have hall : ∀ d : ZMod 5 × ZMod 5 × ZMod 5,
      Nat.card {μ : {μ : YoungDiagram // μ.card = 25 * K + 24} // crank125 α j K μ = d} =
        Nat.card {μ : {μ : YoungDiagram // μ.card = 25 * K + 24} // crank125 α j K μ = c} := by
    rintro ⟨a, b, v⟩
    obtain ⟨a', b', v'⟩ := c
    rw [Nat.card_congr (classEquiv α j K a b v), Nat.card_congr (classEquiv α j K a' b' v')]
    exact card_class α j hα hj K hK a b v a' b' v'
  rw [← natCard_young, ← Nat.card_congr (Equiv.sigmaFiberEquiv (crank125 α j K)), Nat.card_sigma]
  simp_rw [hall]
  rw [sum_const, card_univ, smul_eq_mul]
  rfl

end TA
