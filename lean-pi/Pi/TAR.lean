import Pi.TA
import Pi.Model
import Pi.PropBfull
/-! # The statistic `t_A` on `A₀`, part with one part size: `R₁(K)` and the model

Item 5(a) of the README list, second half. When `T` has a single part size `ν` (`supp Q = {ν}`), `(κ', Q)` is the tuple
`(|π|, |κ'|, c(κ'), k, m, π)` of the model of `Pi/Model.lean`: `k` parts of size `ν` spread over the multiplicity
vector `m` (a canonical necklace) and the partition `π` of the common parts. `rEquiv` is this bijection, with flat
tuples; `card_rFibre`: the number of elements of this part of `A₀` with `L = αQ(c) + jQ(m) = v` is `modelCount`. -/
namespace TA

open Finset Abacus Diag Pi
open Crank.K125.LemmaN (wA wB)

section single
variable {Q : Fin 5 → YoungDiagram}

/-- The part size of `T` when there is only one (the sum of the singleton). -/
def nu (Q : Fin 5 → YoungDiagram) : ℕ := (supp Q).sum id

/-- Its multiplicity vector `m`. -/
def mvec (Q : Fin 5 → YoungDiagram) : Fin 5 → ℕ := fun i => tup Q (nu Q) (ofFin i)

/-- The number of parts `k = Σ mᵢ`. -/
def kpar (Q : Fin 5 → YoungDiagram) : ℕ := ∑ i, mvec Q i

lemma size_empty (h : supp Q = ∅) : Free.size (supp Q) (tup Q) = 0 := by rw [Free.size, h, sum_empty]

lemma supp_eq (h1 : ¬ 2 ≤ (supp Q).card) (h5 : ¬ 5 ∣ tsize Q) : supp Q = {nu Q} := by
  have hne : (supp Q).card ≠ 0 := by
    intro h0
    have := size_empty (card_eq_zero.1 h0)
    rw [tsize_eq, this] at h5
    omega
  obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : (supp Q).card = 1)
  rw [nu, ha, sum_singleton, id]

lemma sum_vec (f : ZMod 5 → ℕ) : ∑ i, f i = ∑ i : Fin 5, f (ofFin i) := by
  rw [sum_zmod5, Fin.sum_univ_five]; rfl

lemma size_single (hs : supp Q = {nu Q}) : Free.size (supp Q) (tup Q) = nu Q * kpar Q := by
  rw [Free.size, hs, sum_singleton, kpar, sum_vec]
  rfl

lemma tsize_single (hs : supp Q = {nu Q}) : tsize Q = nu Q * kpar Q + 5 * (piM Q).sum := by
  rw [tsize_eq, size_single hs]

lemma wsum_single (hs : supp Q = {nu Q}) : Free.wsum (supp Q) (tup Q) = (nu Q : ZMod 5) * wA (mvec Q) := by
  unfold Free.wsum Free.comp wA
  rw [hs, sum_zmod5, Fin.sum_univ_five]
  simp only [sum_singleton]
  push_cast
  simp only [mvec, ofFin_0, ofFin_1, ofFin_2, ofFin_3, ofFin_4, Fin.val_zero, Fin.val_one, Fin.val_two]
  have e3 : (((3 : Fin 5) : ℕ) : ZMod 5) = 3 := rfl
  have e4 : (((4 : Fin 5) : ℕ) : ZMod 5) = 4 := rfl
  rw [e3, e4]
  push_cast
  ring

lemma tup_single (hs : supp Q = {nu Q}) : tup Q = fun n i => if n = nu Q then mvec Q (toFin i) else 0 := by
  funext n i
  split_ifs with h
  · subst h; rfl
  · have : n ∉ supp Q := by rw [hs, mem_singleton]; exact h
    have h0 : tup Q n = 0 := by by_contra h0; exact this ((tup_ne_zero_iff Q n).1 h0)
    rw [h0]; rfl

end single

/-- The model tuples `(|π|, |κ'|, c, k, m, π)`. -/
abbrev MTup := ℕ × ℕ × C4 × ℕ × (Fin 5 → ℕ) × Multiset ℕ

instance : DecidableEq (Fin 5 → ℕ) := inferInstance
instance : DecidableEq MTup := instDecidableEqProd

/-- The multisets of parts of the partitions of `n`. -/
def partSet (n : ℕ) : Finset (Multiset ℕ) := (univ : Finset n.Partition).image (·.parts)

lemma card_partSet (n : ℕ) : (partSet n).card = Fintype.card n.Partition :=
  card_image_of_injective _ (fun a b h => Nat.Partition.ext h)

lemma mem_partSet {n : ℕ} {π : Multiset ℕ} : π ∈ partSet n ↔ (∀ x ∈ π, 0 < x) ∧ π.sum = n := by
  simp only [partSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨fun x hx => p.parts_pos hx, p.parts_sum⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨π, fun hx => h1 _ hx, h2⟩, rfl⟩

/-- The inner layer: necklaces and partitions for fixed `(|π|, |κ'|, c, k)`. -/
def layer (q2 p1 : ℕ) (c : C4) (k : ℕ) : Finset MTup :=
  ((Neck k) ×ˢ (partSet q2)).image fun mp => (q2, p1, c, k, mp.1, mp.2)

/-- **The model set of `R₁(K)`** as a finset of flat tuples. -/
def modelSet (K : ℕ) : Finset MTup :=
  (antidiagonal K).biUnion fun q =>
    ((antidiagonal (5 * q.1 + 4)).filter (fun p => ¬ 5 ∣ p.2)).biUnion fun p =>
      (coreSet (8 * (p.1 : ℤ) + 8) (p.1 : ℤ)).biUnion fun c =>
        p.2.divisors.biUnion fun k => layer q.2 p.1 c k

lemma mem_modelSet {K : ℕ} {t : MTup} : t ∈ modelSet K ↔
    t.1 ≤ K ∧ t.2.1 ≤ 5 * (K - t.1) + 4 ∧ ¬ 5 ∣ (5 * (K - t.1) + 4 - t.2.1) ∧
      t.2.2.1 ∈ coreSet (8 * (t.2.1 : ℤ) + 8) (t.2.1 : ℤ) ∧ t.2.2.2.1 ∈ (5 * (K - t.1) + 4 - t.2.1).divisors ∧
      t.2.2.2.2.1 ∈ Neck t.2.2.2.1 ∧ t.2.2.2.2.2 ∈ partSet t.1 := by
  obtain ⟨q2, p1, c, k, m, π⟩ := t
  simp only [modelSet, layer, mem_biUnion, mem_filter, HasAntidiagonal.mem_antidiagonal, mem_image, mem_product, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, ⟨⟨d, e⟩, ⟨hde, h5⟩, c', hc', k', hk', ⟨m', π'⟩, ⟨hm, hπ⟩, h1, h2, h3, h4, h5', h6⟩⟩
    simp only at hab hde h5 hc' hk' hm hπ h1 h2 h3 h4 h5' h6
    subst h1 h2 h3 h4 h5' h6
    refine ⟨by omega, by omega, by convert h5 using 2; omega, hc', by convert hk' using 2; omega, hm, hπ⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨K - q2, q2⟩, by omega, ⟨p1, 5 * (K - q2) + 4 - p1⟩, ⟨by omega, h3⟩, c, h4, k, h5, ⟨m, π⟩, ⟨h6, h7⟩,
      rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma lin_mod (c : C4) (p1 : ℕ) (h : size2 c = 2 * (p1 : ℤ)) : (lin c - p1) % 5 = 0 := by
  unfold size2 at h
  unfold lin
  generalize (c.c1 + c.c2 + c.c3 + c.c4) ^ 2 + c.c1 ^ 2 + c.c2 ^ 2 + c.c3 ^ 2 + c.c4 ^ 2 = A at h
  omega

lemma unit_of_ndvd {a b : ℕ} (h : ¬ 5 ∣ a * b) : (a : ZMod 5) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun ha => h (Dvd.dvd.mul_right ha b)

/-- The forward map: `(κ', Q) ↦ (|π|, |κ'|, c(κ'), k, m, π)`. -/
noncomputable def toModel (x : SetA N 0) : MTup :=
  ((piM x.1.2).sum, x.1.1.card, Phi x.1.1, kpar x.1.2, mvec x.1.2, piM x.1.2)

lemma toModel_mem {K : ℕ} (x : SetA (5 * K + 4) 0) (h1 : ¬ 2 ≤ (supp x.1.2).card) : toModel x ∈ modelSet K := by
  have hs := supp_eq h1 (ndvd_A x)
  have ht := tsize_A x
  rw [tsize_single hs] at ht
  have h5 := ndvd_A x
  rw [tsize_single hs] at h5
  have hc := size2_Phi x.2.1
  generalize hn : nu x.1.2 * kpar x.1.2 = n at ht h5
  have hn5 : ¬ 5 ∣ n := fun h => h5 (by omega)
  have hpe : 5 * (K - (piM x.1.2).sum) + 4 - x.1.1.card = n := by omega
  rw [mem_modelSet]
  simp only [toModel]
  rw [hpe]
  refine ⟨by omega, by omega, hn5, mem_coreSet.2 ⟨by rw [hc]; ring, lin_mod _ _ hc⟩,
    Nat.mem_divisors.2 ⟨⟨nu x.1.2, by rw [← hn, mul_comm]⟩, by omega⟩, ?_, mem_partSet.2 ⟨piM_pos _, rfl⟩⟩
  refine mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 rfl, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := exists_zero x.1.2 (nu x.1.2)
    exact ⟨toFin i, hi⟩
  · have hw := wsum_single hs
    rw [← wsum_eq, wsum_A] at hw
    have hu : (nu x.1.2 : ZMod 5) ≠ 0 := unit_of_ndvd (a := nu x.1.2) (b := kpar x.1.2) (by rw [hn]; exact hn5)
    exact (mul_eq_zero.1 hw.symm).resolve_left hu

/-- `T` with the single part size `ν` and multiplicity vector `m`. -/
def Tof (ν : ℕ) (m : Fin 5 → ℕ) : Free.Tup := fun n i => if n = ν then m (toFin i) else 0

/-- The part size of a model tuple: `(5(K − |π|) + 4 − |κ'|)/k`. -/
def nuOf (K : ℕ) (t : MTup) : ℕ := (5 * (K - t.1) + 4 - t.2.1) / t.2.2.2.1

/-- The 5-tuple of a model tuple. -/
def QOf (K : ℕ) (t : MTup) : Fin 5 → YoungDiagram := rebuild {nuOf K t} (Tof (nuOf K t) t.2.2.2.2.1) t.2.2.2.2.2

section back
variable {K : ℕ} {t : MTup}

lemma facts (ht : t ∈ modelSet K) :
    t.1 ≤ K ∧ t.2.1 ≤ 5 * (K - t.1) + 4 ∧ ¬ 5 ∣ (5 * (K - t.1) + 4 - t.2.1) ∧
      0 < t.2.2.2.1 ∧ nuOf K t * t.2.2.2.1 = 5 * (K - t.1) + 4 - t.2.1 ∧ 0 < nuOf K t ∧
      ∑ i, t.2.2.2.2.1 i = t.2.2.2.1 ∧ (∃ i, t.2.2.2.2.1 i = 0) ∧ wA t.2.2.2.2.1 = 0 ∧
      (∀ x ∈ t.2.2.2.2.2, 0 < x) ∧ t.2.2.2.2.2.sum = t.1 ∧ size2 t.2.2.1 = 2 * (t.2.1 : ℤ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem_modelSet.1 ht
  obtain ⟨hd, hn0⟩ := Nat.mem_divisors.1 h5
  have hk : 0 < t.2.2.2.1 := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0)
  have hnu : nuOf K t * t.2.2.2.1 = 5 * (K - t.1) + 4 - t.2.1 := Nat.div_mul_cancel hd
  have hnu0 : 0 < nuOf K t := by
    rcases Nat.eq_zero_or_pos (nuOf K t) with h | h
    · rw [h, zero_mul] at hnu; omega
    · exact h
  obtain ⟨hm1, hm2, hm3⟩ := mem_filter.1 h6
  obtain ⟨hp1, hp2⟩ := mem_partSet.1 h7
  obtain ⟨hc1, -⟩ := mem_coreSet.1 h4
  exact ⟨h1, h2, h3, hk, hnu, hnu0, Finset.Nat.mem_antidiagonalTuple.1 hm1, hm2, hm3, hp1, hp2, by linarith⟩

lemma W_Tof (ht : t ∈ modelSet K) : W {nuOf K t} (Tof (nuOf K t) t.2.2.2.2.1) := by
  obtain ⟨-, -, -, hk, -, hnu0, hsum, ⟨i, hi⟩, -⟩ := facts ht
  refine ⟨fun n => ?_, fun n hn => by rw [mem_singleton.1 hn]; exact hnu0, fun n hn => ?_⟩
  · rw [mem_singleton]
    constructor
    · intro h; by_contra hne; exact h (funext fun i => by simp [Tof, hne])
    · intro h0 hz
      subst h0
      have : ∀ i, t.2.2.2.2.1 i = 0 := fun i => by
        have := congrFun hz (ofFin i); simpa [Tof] using this
      simp only [this, sum_const_zero] at hsum
      omega
  · rw [mem_singleton.1 hn]; exact ⟨ofFin i, by simp [Tof, hi]⟩

lemma supp_QOf (ht : t ∈ modelSet K) : supp (QOf K t) = {nuOf K t} := supp_rebuild (W_Tof ht) (facts ht).2.2.2.2.2.2.2.2.2.1
lemma tup_QOf (ht : t ∈ modelSet K) : tup (QOf K t) = Tof (nuOf K t) t.2.2.2.2.1 :=
  tup_rebuild (W_Tof ht) (facts ht).2.2.2.2.2.2.2.2.2.1
lemma piM_QOf (ht : t ∈ modelSet K) : piM (QOf K t) = t.2.2.2.2.2 :=
  piM_rebuild (W_Tof ht) (facts ht).2.2.2.2.2.2.2.2.2.1

lemma nu_QOf (ht : t ∈ modelSet K) : nu (QOf K t) = nuOf K t := by rw [nu, supp_QOf ht, sum_singleton, id]

lemma mvec_QOf (ht : t ∈ modelSet K) : mvec (QOf K t) = t.2.2.2.2.1 := by
  funext i
  rw [mvec, nu_QOf ht, tup_QOf ht]
  simp [Tof]

lemma kpar_QOf (ht : t ∈ modelSet K) : kpar (QOf K t) = t.2.2.2.1 := by
  rw [kpar, mvec_QOf ht]; exact (facts ht).2.2.2.2.2.2.1

lemma hs_QOf (ht : t ∈ modelSet K) : supp (QOf K t) = {nu (QOf K t)} := by rw [nu_QOf ht, supp_QOf ht]

lemma tsize_QOf (ht : t ∈ modelSet K) : tsize (QOf K t) = (5 * (K - t.1) + 4 - t.2.1) + 5 * t.1 := by
  rw [tsize_single (hs_QOf ht), nu_QOf ht, kpar_QOf ht, (facts ht).2.2.2.2.1, piM_QOf ht,
    (facts ht).2.2.2.2.2.2.2.2.2.2.1]

lemma card_core (ht : t ∈ modelSet K) : (coreEquiv.symm t.2.2.1).1.card = t.2.1 := by
  have h := size_symm t.2.2.1
  rw [(facts ht).2.2.2.2.2.2.2.2.2.2.2] at h
  omega

/-- The backward map. -/
noncomputable def fromModel (t : ↥(modelSet K)) : SetA (5 * K + 4) 0 :=
  ⟨((coreEquiv.symm t.1.2.2.1).1, QOf K t.1), (coreEquiv.symm t.1.2.2.1).2, by
    change _ + tsize _ = _
    have := facts t.2
    rw [tsize_QOf t.2, card_core t.2]; omega, by
    change ¬ 5 ∣ tsize _
    have := facts t.2
    rw [tsize_QOf t.2]; omega, by
    rw [wsum_eq, wsum_single (hs_QOf t.2), mvec_QOf t.2, (facts t.2).2.2.2.2.2.2.2.2.1, mul_zero]⟩

lemma fromModel_one (t : ↥(modelSet K)) : ¬ 2 ≤ (supp (fromModel t).1.2).card := by
  change ¬ 2 ≤ (supp (QOf K t.1)).card
  rw [supp_QOf t.2, card_singleton]; omega

end back

lemma nuOf_toModel {K : ℕ} (x : SetA (5 * K + 4) 0) (h1 : ¬ 2 ≤ (supp x.1.2).card) :
    nuOf K (toModel x) = nu x.1.2 := by
  have hs := supp_eq h1 (ndvd_A x)
  have ht := tsize_A x
  rw [tsize_single hs] at ht
  have hk := (facts (toModel_mem x h1)).2.2.2.1
  simp only [toModel] at hk
  have e : 5 * (K - (piM x.1.2).sum) + 4 - x.1.1.card = nu x.1.2 * kpar x.1.2 := by
    generalize nu x.1.2 * kpar x.1.2 = n at ht ⊢; omega
  simp only [nuOf, toModel]
  rw [e, Nat.mul_div_cancel _ hk]

/-- **`R₁(K)` is the model**: the part of `A₀` with one part size is in bijection with `modelSet K`. -/
noncomputable def rEquiv (K : ℕ) : {x : SetA (5 * K + 4) 0 // ¬ 2 ≤ (supp x.1.2).card} ≃ ↥(modelSet K) where
  toFun x := ⟨toModel x.1, toModel_mem x.1 x.2⟩
  invFun t := ⟨fromModel t, fromModel_one t⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    have hs := supp_eq x.2 (ndvd_A x.1)
    refine Prod.ext ?_ ?_
    · change (coreEquiv.symm (Phi x.1.1.1)).1 = x.1.1.1
      rw [symm_phi x.1.2.1]
    · change QOf K (toModel x.1) = x.1.1.2
      rw [QOf, nuOf_toModel x.1 x.2]
      simp only [toModel]
      have e : Tof (nu x.1.1.2) (mvec x.1.1.2) = tup x.1.1.2 := by
        rw [tup_single hs]; rfl
      rw [e, ← hs, rebuild_self]
  right_inv t := by
    apply Subtype.ext
    change toModel (fromModel t) = t.1
    obtain ⟨⟨q2, p1, c, k, m, π⟩, ht⟩ := t
    simp only [toModel, fromModel]
    have f := facts ht
    rw [piM_QOf ht, card_core ht, phi_symm, kpar_QOf ht, mvec_QOf ht]
    simp only at f ⊢
    rw [f.2.2.2.2.2.2.2.2.2.2.1]

/-- `t_A` on the part with one part size: `L = αQ(c(κ')) + jQ(m)`. -/
def statR (α j : ZMod 5) (x : SetA N 0) : ZMod 5 := statL α j (Phi x.1.1) (mvec x.1.2)

lemma card_filter_sub {s : Finset MTup} (p : MTup → Prop) [DecidablePred p] :
    Nat.card {t : ↥s // p t.1} = (s.filter p).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun t => ⟨t.1.1, mem_filter.2 ⟨t.1.2, t.2⟩⟩
      invFun := fun t => ⟨⟨t.1, (mem_filter.1 t.2).1⟩, (mem_filter.1 t.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **The fibres of `t_A` on `R₁(K)`**: as many elements as model tuples with `L = v`. -/
theorem card_rFibre (K : ℕ) (α j v : ZMod 5) :
    Nat.card {x : SetA (5 * K + 4) 0 // ¬ 2 ≤ (supp x.1.2).card ∧ statR α j x = v} =
      ((modelSet K).filter (fun t => statL α j t.2.2.1 t.2.2.2.2.1 = v)).card := by
  rw [← card_filter_sub]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans ?_)
  exact (rEquiv K).subtypeEquiv (fun x => Iff.rfl)

section count
variable (α j v : ZMod 5)

lemma mem_layer {q2 p1 : ℕ} {c : C4} {k : ℕ} {e : MTup} (h : e ∈ layer q2 p1 c k) :
    e.1 = q2 ∧ e.2.1 = p1 ∧ e.2.2.1 = c ∧ e.2.2.2.1 = k := by
  obtain ⟨mp, -, rfl⟩ := mem_image.1 h
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma disj_of_key {ι : Type*} {s : Finset ι} (t : ι → Finset MTup) (key : MTup → ι)
    (h : ∀ x ∈ s, ∀ e ∈ t x, key e = x) : (s : Set ι).PairwiseDisjoint t := by
  intro x hx y hy hxy
  exact Finset.disjoint_left.2 fun e ex ey => hxy ((h x hx e ex).symm.trans (h y hy e ey))

lemma card_layer (q2 p1 : ℕ) (c : C4) (k : ℕ) :
    ((layer q2 p1 c k).filter (fun t => statL α j t.2.2.1 t.2.2.2.2.1 = v)).card =
      ((Neck k).filter (fun m => statL α j c m = v)).card * Fintype.card q2.Partition := by
  rw [layer, filter_image, card_image_of_injective]
  · rw [← card_partSet, ← card_product]
    congr 1
    ext ⟨m, π⟩
    simp only [mem_filter, mem_product]
    tauto
  · intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.2.2.2.1 h.2.2.2.2.2

/-- **The model set counts `modelCount`.** -/
theorem card_modelSet (K : ℕ) :
    ((modelSet K).filter (fun t => statL α j t.2.2.1 t.2.2.2.2.1 = v)).card = modelCount K α j v := by
  unfold modelSet modelCount
  simp only [filter_biUnion]
  rw [card_biUnion (disj_of_key _ (fun e => (K - e.1, e.1)) fun q hq e he => ?_)]
  swap
  · obtain ⟨p, -, he⟩ := mem_biUnion.1 he
    obtain ⟨c, -, he⟩ := mem_biUnion.1 he
    obtain ⟨k, -, he⟩ := mem_biUnion.1 he
    have h1 := (mem_layer (mem_filter.1 he).1).1
    rw [h1]
    have := mem_antidiagonal.1 hq
    ext <;> simp only <;> omega
  refine sum_congr rfl fun q hq => ?_
  rw [card_biUnion (disj_of_key _ (fun e => (e.2.1, 5 * q.1 + 4 - e.2.1)) fun p hp e he => ?_)]
  swap
  · obtain ⟨c, -, he⟩ := mem_biUnion.1 he
    obtain ⟨k, -, he⟩ := mem_biUnion.1 he
    have h1 := (mem_layer (mem_filter.1 he).1).2.1
    rw [h1]
    have := mem_antidiagonal.1 (mem_filter.1 hp).1
    ext <;> simp only <;> omega
  rw [sum_filter, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with h5
  · rw [zero_mul]
  · rw [card_biUnion (disj_of_key _ (fun e => e.2.2.1) fun c _ e he => ?_)]
    swap
    · obtain ⟨k, -, he⟩ := mem_biUnion.1 he
      exact (mem_layer (mem_filter.1 he).1).2.2.1
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [card_biUnion (disj_of_key _ (fun e => e.2.2.2.1) fun k _ e he => (mem_layer (mem_filter.1 he).1).2.2.2)]
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [card_layer, card_filter]

end count

end TA
