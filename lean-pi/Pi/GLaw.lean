import Pi.Littlewood
import Pi.YoungPart
import Pi.PartGF
/-! # Theorem G, part 1: the law of (charges of the 5-core, sizes of the 5-quotient)

Computational result `cr:G` of the article: no statistic `s = a·c + b·m` (`c` the charges of the 5-core,
`m_r = |Q_r|` the sizes of the 5-quotient) is equidistributed modulo 125 on the partitions of 99 or 124.
Here: by Littlewood's decomposition (`littlewoodEquiv`) and the charges of the cores (`coreEquiv`), every sum over the
partitions of `n` of a function of `(Φ λ, |Q|)` is a sum over the vectors `c` with `size2 c = 2(n − 5w)` and the
compositions `m` of `w`, weighted by `Π p(m_r)` (`law`). In `ZMod P` with `g` of order 125 the character sum
`Σ_λ g^{s(λ)}` factorises as `Tsp = Σ_w A_w · B_w` (`sum_eq_Tsp`), and equidistribution modulo 125 forces
`Tsp (e • v) = 0` for every `e ≠ 0` (`Tsp_zero_of_equi`); `Tsp` only depends on the multiset of the `b`-coordinates
(`Tsp_perm`). -/
namespace GT

open Finset Abacus

/-! ## Finsets of Young diagrams, cores and quotients -/

/-- The Young diagrams of size `k`. -/
noncomputable def ydFin (k : ℕ) : Finset YoungDiagram :=
  (univ : Finset {μ : YoungDiagram // μ.card = k}).map (Function.Embedding.subtype _)

lemma mem_ydFin {k : ℕ} {μ : YoungDiagram} : μ ∈ ydFin k ↔ μ.card = k := by
  simp [ydFin]

lemma card_ydFin (k : ℕ) : (ydFin k).card = Fintype.card k.Partition := by
  rw [ydFin, card_map, card_univ]
  exact Fintype.card_congr (youngEquivPartition k)

/-- A box that contains every charge vector of a core of size `N` (`Pi.core_mem_box`). -/
def cbox (B : ℤ) : Finset Pi.C4 :=
  (Icc (-B) B ×ˢ Icc (-B) B ×ˢ Icc (-B) B ×ˢ Icc (-B) B).image
    (fun t : ℤ × ℤ × ℤ × ℤ => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ : Pi.C4))

/-- The charge vectors of the 5-cores of size `N`. -/
def cset (N : ℕ) : Finset Pi.C4 := (cbox (8 * N + 10)).filter (fun c => Pi.size2 c = 2 * N)

lemma mem_cset {N : ℕ} {c : Pi.C4} : c ∈ cset N ↔ Pi.size2 c = 2 * N := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    refine mem_filter.2 ⟨mem_image.2 ⟨(c.c1, c.c2, c.c3, c.c4), ?_, rfl⟩, h⟩
    have := Pi.core_mem_box (m := c) (N := 8 * N + 8) (by rw [h]; ring)
    simp only [mem_product, mem_Icc]
    omega

/-- The 5-cores of size `N`. -/
noncomputable def coreFin (N : ℕ) : Finset YoungDiagram := (cset N).image (fun c => (coreEquiv.symm c).1)

lemma mem_coreFin {N : ℕ} {κ : YoungDiagram} : κ ∈ coreFin N ↔ IsCore 5 κ ∧ κ.card = N := by
  rw [coreFin, mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [mem_cset] at hc
    have hs := coreEquiv_size2 (coreEquiv.symm c)
    rw [Equiv.apply_symm_apply, hc] at hs
    exact ⟨(coreEquiv.symm c).2, by omega⟩
  · rintro ⟨hκ, hN⟩
    refine ⟨Phi κ, mem_cset.2 (by rw [size2_Phi hκ, hN]), ?_⟩
    have : coreEquiv.symm (Phi κ) = ⟨κ, hκ⟩ := coreEquiv.symm_apply_eq.2 rfl
    rw [this]

lemma sum_coreFin {R : Type*} [AddCommMonoid R] (N : ℕ) (G : Pi.C4 → R) :
    ∑ κ ∈ coreFin N, G (Phi κ) = ∑ c ∈ cset N, G c := by
  rw [coreFin, sum_image (fun c _ c' _ h => by
    have := congrArg Phi h
    rwa [Phi_symm, Phi_symm] at this)]
  exact sum_congr rfl (fun c _ => by rw [Phi_symm])

/-- The 5-tuples of Young diagrams of total size `w`, by the sizes of the components. -/
noncomputable def qFin (w : ℕ) : Finset (Fin 5 → YoungDiagram) :=
  (Finset.Nat.antidiagonalTuple 5 w).biUnion (fun m => Fintype.piFinset (fun r => ydFin (m r)))

lemma mem_qFin {w : ℕ} {q : Fin 5 → YoungDiagram} : q ∈ qFin w ↔ ∑ r, (q r).card = w := by
  rw [qFin, mem_biUnion]
  constructor
  · rintro ⟨m, hm, hq⟩
    rw [Finset.Nat.mem_antidiagonalTuple] at hm
    rw [Fintype.mem_piFinset] at hq
    rw [← hm]
    exact sum_congr rfl (fun r _ => mem_ydFin.1 (hq r))
  · intro h
    exact ⟨fun r => (q r).card, Finset.Nat.mem_antidiagonalTuple.2 h,
      Fintype.mem_piFinset.2 (fun r => mem_ydFin.2 rfl)⟩

/-- Sums over the quotients of total size `w` are sums over the compositions of `w`, weighted by `Π p(m_r)`. -/
lemma sum_qFin {R : Type*} [AddCommMonoid R] (w : ℕ) (H : (Fin 5 → ℕ) → R) :
    ∑ q ∈ qFin w, H (fun r => (q r).card) =
      ∑ m ∈ Finset.Nat.antidiagonalTuple 5 w, (∏ r, Fintype.card (m r).Partition) • H m := by
  rw [qFin, sum_biUnion]
  · refine sum_congr rfl (fun m _ => ?_)
    have : ∀ q ∈ Fintype.piFinset (fun r => ydFin (m r)), H (fun r => (q r).card) = H m := by
      intro q hq
      rw [Fintype.mem_piFinset] at hq
      congr 1; funext r; exact mem_ydFin.1 (hq r)
    rw [sum_congr rfl this, sum_const, Fintype.card_piFinset]
    simp only [card_ydFin]
  · intro m _ m' _ hne
    rw [Function.onFun, disjoint_left]
    intro q hq hq'
    rw [Fintype.mem_piFinset] at hq hq'
    exact hne (funext fun r => (mem_ydFin.1 (hq r)).symm.trans (mem_ydFin.1 (hq' r)))

/-- The pairs (core, quotient) of the partitions of `n`. -/
noncomputable def pairs (n : ℕ) : Finset (YoungDiagram × (Fin 5 → YoungDiagram)) :=
  (range (n / 5 + 1)).biUnion (fun w => coreFin (n - 5 * w) ×ˢ qFin w)

lemma mem_pairs {n : ℕ} {p : YoungDiagram × (Fin 5 → YoungDiagram)} :
    p ∈ pairs n ↔ IsCore 5 p.1 ∧ p.1.card + 5 * ∑ r, (p.2 r).card = n := by
  rw [pairs, mem_biUnion]
  have h5 := Nat.div_mul_le_self n 5
  constructor
  · rintro ⟨w, hw, hp⟩
    rw [mem_range] at hw
    rw [mem_product, mem_coreFin, mem_qFin] at hp
    refine ⟨hp.1.1, ?_⟩
    rw [hp.1.2, hp.2]
    have : w ≤ n / 5 := by omega
    have : w * 5 ≤ n / 5 * 5 := Nat.mul_le_mul_right 5 this
    omega
  · rintro ⟨hc, hn⟩
    refine ⟨∑ r, (p.2 r).card, mem_range.2 ?_, mem_product.2 ⟨mem_coreFin.2 ⟨hc, by omega⟩, mem_qFin.2 rfl⟩⟩
    have : ∑ r, (p.2 r).card ≤ n / 5 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
    omega

open Classical in
/-- The inverse of Littlewood's map on the pairs. -/
noncomputable def unpair (p : YoungDiagram × (Fin 5 → YoungDiagram)) : YoungDiagram :=
  if h : IsCore 5 p.1 then littlewoodEquiv.symm (⟨p.1, h⟩, p.2) else ⊥

lemma littlewoodEquiv_apply (μ : YoungDiagram) : littlewoodEquiv μ = (⟨core μ, isCore_core μ⟩, quot μ) := rfl

lemma unpair_spec {p : YoungDiagram × (Fin 5 → YoungDiagram)} (h : IsCore 5 p.1) :
    core (unpair p) = p.1 ∧ quot (unpair p) = p.2 := by
  have e := littlewoodEquiv.apply_symm_apply (⟨p.1, h⟩, p.2)
  rw [littlewoodEquiv_apply] at e
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
  rw [unpair, dif_pos h]
  exact e

/-- **Littlewood's decomposition on sums.** -/
lemma sum_young {R : Type*} [AddCommMonoid R] (n : ℕ) (F : YoungDiagram × (Fin 5 → YoungDiagram) → R) :
    ∑ μ ∈ ydFin n, F (core μ, quot μ) = ∑ p ∈ pairs n, F p := by
  refine sum_nbij' (fun μ => (core μ, quot μ)) unpair ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro μ hμ
    rw [mem_ydFin] at hμ
    rw [mem_pairs]
    exact ⟨isCore_core μ, by rw [← hμ, card_eq_core_add_quot μ]⟩
  · intro p hp
    rw [mem_pairs] at hp
    rw [mem_ydFin, card_eq_core_add_quot, (unpair_spec hp.1).1, (unpair_spec hp.1).2]
    exact hp.2
  · intro μ _
    rw [unpair, dif_pos (isCore_core μ)]
    simp only
    rw [← littlewoodEquiv_apply, Equiv.symm_apply_apply]
  · intro p hp
    rw [mem_pairs] at hp
    rw [(unpair_spec hp.1).1, (unpair_spec hp.1).2]

/-- **The law.** A sum over the partitions of `n` of a function of the charges and the quotient sizes. -/
theorem law {R : Type*} [AddCommMonoid R] (n : ℕ) (G : Pi.C4 → (Fin 5 → ℕ) → R) :
    ∑ μ ∈ ydFin n, G (Phi μ) (fun r => (quot μ r).card) =
      ∑ w ∈ range (n / 5 + 1), ∑ c ∈ cset (n - 5 * w),
        ∑ m ∈ Finset.Nat.antidiagonalTuple 5 w, (∏ r, Fintype.card (m r).Partition) • G c m := by
  have e1 : ∑ μ ∈ ydFin n, G (Phi μ) (fun r => (quot μ r).card) =
      ∑ μ ∈ ydFin n, (fun p : YoungDiagram × (Fin 5 → YoungDiagram) => G (Phi p.1) (fun r => (p.2 r).card))
        (core μ, quot μ) :=
    sum_congr rfl (fun μ _ => by simp only [Phi_core])
  rw [e1, sum_young n (fun p => G (Phi p.1) (fun r => (p.2 r).card)), pairs, sum_biUnion]
  · refine sum_congr rfl (fun w _ => ?_)
    rw [sum_product]
    simp only
    rw [← sum_coreFin (n - 5 * w) (fun c => ∑ m ∈ Finset.Nat.antidiagonalTuple 5 w,
      (∏ r, Fintype.card (m r).Partition) • G c m)]
    exact sum_congr rfl (fun κ _ => sum_qFin w (G (Phi κ)))
  · intro w _ w' _ hne
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    rw [mem_product, mem_qFin] at hp hp'
    exact hne (hp.2.symm.trans hp'.2)

/-! ## Character sums in `ZMod P` -/

/-- The `a`-part of the statistic: `a₁c₁ + a₂c₂ + a₃c₃ + a₄c₄`. -/
def adot (v : Fin 9 → ZMod 125) (c : Pi.C4) : ZMod 125 :=
  v 0 * c.c1 + v 1 * c.c2 + v 2 * c.c3 + v 3 * c.c4

/-- The `b`-part of the statistic: `Σ_r b_r m_r`, `b_r = v (4 + r)`. -/
def bdot (v : Fin 9 → ZMod 125) (m : Fin 5 → ℕ) : ZMod 125 := ∑ r : Fin 5, v (Fin.natAdd 4 r) * m r

/-- **The statistic of Theorem G** (modulo 125): `a·c(κ) + b·|Q|`. -/
noncomputable def gstat (v : Fin 9 → ZMod 125) (μ : YoungDiagram) : ZMod 125 :=
  adot v (Phi μ) + bdot v (fun r => (quot μ r).card)

variable {P : ℕ} (g : ZMod P)

/-- `A_N(v) = Σ_{size2 c = 2N} g^{a·c}`. -/
noncomputable def Asp (v : Fin 9 → ZMod 125) (N : ℕ) : ZMod P := ∑ c ∈ cset N, g ^ (adot v c).val

/-- `B_w(v) = Σ_{|m| = w} Π_r p(m_r) · g^{b·m}`. -/
noncomputable def Bsp (v : Fin 9 → ZMod 125) (w : ℕ) : ZMod P :=
  ∑ m ∈ Finset.Nat.antidiagonalTuple 5 w, (∏ r, (Fintype.card (m r).Partition : ZMod P)) * g ^ (bdot v m).val

/-- `T(v) = Σ_w A_{n−5w}(v) B_w(v)`. -/
noncomputable def Tsp (n : ℕ) (v : Fin 9 → ZMod 125) : ZMod P :=
  ∑ w ∈ range (n / 5 + 1), Asp g v (n - 5 * w) * Bsp g v w

variable {g}

lemma pow_mod125 (hg : g ^ 125 = 1) (a : ℕ) : g ^ (a % 125) = g ^ a := by
  conv_rhs => rw [← Nat.mod_add_div a 125, pow_add, pow_mul, hg, one_pow, mul_one]

lemma pow_val_add (hg : g ^ 125 = 1) (x y : ZMod 125) : g ^ (x + y).val = g ^ x.val * g ^ y.val := by
  rw [ZMod.val_add, pow_mod125 hg, pow_add]

/-- **The character sum factorises.** -/
theorem sum_eq_Tsp (hg : g ^ 125 = 1) (n : ℕ) (v : Fin 9 → ZMod 125) :
    ∑ μ ∈ ydFin n, g ^ (gstat v μ).val = Tsp g n v := by
  have := law (R := ZMod P) n (fun c m => g ^ (adot v c + bdot v m).val)
  simp only [gstat] at this ⊢
  rw [this, Tsp]
  refine sum_congr rfl (fun w _ => ?_)
  rw [Asp, Bsp, sum_mul_sum]
  refine sum_congr rfl (fun c _ => sum_congr rfl (fun m _ => ?_))
  rw [pow_val_add hg, nsmul_eq_mul]
  push_cast
  ring

/-! ## Equidistribution forces the zeros -/

lemma sum_fibres {X : Type*} [Fintype X] {R : Type*} [CommRing R] (f : X → ZMod 125) (N : ℕ)
    (hN : ∀ ρ, 125 * Nat.card {x // f x = ρ} = N) (F : ZMod 125 → R) :
    ∑ x, F (f x) = (N / 125 : ℕ) • ∑ ρ, F ρ := by
  classical
  rw [← sum_fiberwise univ f (fun x => F (f x)), smul_sum]
  refine sum_congr rfl (fun ρ _ => ?_)
  have e : ∑ x ∈ univ with f x = ρ, F (f x) = ∑ x ∈ univ with f x = ρ, F ρ :=
    sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2])
  rw [e, sum_const]
  congr 1
  have h1 := hN ρ
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  omega

lemma orderOf_g (hg : g ^ 125 = 1) (hg25 : g ^ 25 ≠ 1) : orderOf g = 125 := by
  have := orderOf_eq_prime_pow (p := 5) (n := 2) (x := g) (by norm_num; exact hg25) (by norm_num; exact hg)
  simpa using this

/-- `Σ_ρ g^{eρ} = 0` for `e ≢ 0 (mod 125)`. -/
lemma sum_pow_zero [Fact P.Prime] (hg : g ^ 125 = 1) (hg25 : g ^ 25 ≠ 1) (e : ZMod 125) (he : e ≠ 0) :
    ∑ ρ : ZMod 125, g ^ (e * ρ).val = 0 := by
  set z := g ^ e.val with hz
  have hz1 : z ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [orderOf_g hg hg25] at hd
    have := ZMod.val_lt e
    have h0 : e.val = 0 := by
      rcases hd with ⟨k, hk⟩
      rcases k with _ | k
      · omega
      · nlinarith
    exact he ((ZMod.val_eq_zero e).1 h0)
  have hz125 : z ^ 125 = 1 := by rw [hz, ← pow_mul, mul_comm, pow_mul, hg, one_pow]
  have e1 : ∀ ρ : ZMod 125, g ^ (e * ρ).val = z ^ ρ.val := by
    intro ρ
    rw [ZMod.val_mul, pow_mod125 hg, hz, pow_mul]
  simp_rw [e1]
  have e2 : ∑ ρ : ZMod 125, z ^ ρ.val = ∑ i ∈ range 125, z ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => z ^ i) 125]
    rfl
  rw [e2, geom_sum_eq hz1, hz125, sub_self, zero_div]

lemma gstat_smul (e : ZMod 125) (v : Fin 9 → ZMod 125) (μ : YoungDiagram) :
    e * gstat v μ = gstat (e • v) μ := by
  simp only [gstat, adot, bdot, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl (fun r _ => by ring)

/-- **Equidistribution modulo 125 forces `T(e • v) = 0` for every `e ≠ 0`.** -/
theorem Tsp_zero_of_equi [Fact P.Prime] (hg : g ^ 125 = 1) (hg25 : g ^ 25 ≠ 1) (n : ℕ)
    (v : Fin 9 → ZMod 125) (k : ZMod 125)
    (hE : ∀ ρ : ZMod 125, 125 * Nat.card {μ : {μ : YoungDiagram // μ.card = n} // gstat v μ.1 + k = ρ} =
      Fintype.card n.Partition)
    (e : ZMod 125) (he : e ≠ 0) : Tsp g n (e • v) = 0 := by
  have hs := sum_fibres (fun μ : {μ : YoungDiagram // μ.card = n} => gstat v μ.1 + k) _ hE
    (fun ρ => g ^ (e * ρ).val)
  rw [sum_pow_zero hg hg25 e he, smul_zero] at hs
  have hu : g ^ (e * k).val ≠ 0 := by
    intro h0
    have : g ^ 125 = 0 := by
      rw [← pow_mod125 hg (e * k).val] at h0
      have hl := ZMod.val_lt (e * k)
      calc g ^ 125 = g ^ ((e * k).val % 125) * g ^ (125 - (e * k).val % 125) := by
            rw [← pow_add]; congr 1; omega
        _ = 0 := by rw [h0, zero_mul]
    rw [hg] at this
    exact one_ne_zero this
  rw [← sum_eq_Tsp hg]
  have e1 : ∑ x : {μ : YoungDiagram // μ.card = n}, g ^ (e * (gstat v x.1 + k)).val =
      g ^ (e * k).val * ∑ μ ∈ ydFin n, g ^ (gstat (e • v) μ).val := by
    rw [ydFin, sum_map, mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    rw [mul_add, pow_val_add hg, gstat_smul, mul_comm]
    rfl
  rw [e1] at hs
  exact (mul_eq_zero.1 hs).resolve_left hu

/-! ## Only the multiset of the `b`-coordinates matters -/

/-- Permute the `b`-coordinates by `σ`. -/
def permB (σ : Equiv.Perm (Fin 5)) (v : Fin 9 → ZMod 125) : Fin 9 → ZMod 125 :=
  Fin.append (fun j : Fin 4 => v (Fin.castAdd 5 j)) (fun r : Fin 5 => v (Fin.natAdd 4 (σ r)))

lemma permB_a (σ : Equiv.Perm (Fin 5)) (v : Fin 9 → ZMod 125) (c : Pi.C4) : adot (permB σ v) c = adot v c := by
  simp only [adot, permB]
  rfl

lemma permB_b (σ : Equiv.Perm (Fin 5)) (v : Fin 9 → ZMod 125) (m : Fin 5 → ℕ) :
    bdot (permB σ v) (m ∘ σ) = bdot v m := by
  simp only [bdot, permB, Fin.append_right, Function.comp_apply]
  exact Equiv.sum_comp σ (fun r => v (Fin.natAdd 4 r) * (m r : ZMod 125))

theorem Bsp_perm (σ : Equiv.Perm (Fin 5)) (v : Fin 9 → ZMod 125) (w : ℕ) :
    Bsp g (permB σ v) w = Bsp g v w := by
  rw [Bsp, Bsp]
  refine sum_nbij' (fun m => m ∘ σ.symm) (fun m => m ∘ σ) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.Nat.mem_antidiagonalTuple] at hm ⊢
    rw [← hm]; exact Equiv.sum_comp σ.symm m
  · intro m hm
    rw [Finset.Nat.mem_antidiagonalTuple] at hm ⊢
    rw [← hm]; exact Equiv.sum_comp σ m
  · intro m _; funext r; simp
  · intro m _; funext r; simp
  · intro m _
    have h1 := permB_b σ v (m ∘ σ.symm)
    have e : (m ∘ σ.symm) ∘ σ = m := by funext r; simp
    rw [e] at h1
    rw [h1]
    congr 1
    exact (Equiv.prod_comp σ.symm (fun r => (Fintype.card (m r).Partition : ZMod P))).symm

theorem Tsp_perm (σ : Equiv.Perm (Fin 5)) (n : ℕ) (v : Fin 9 → ZMod 125) :
    Tsp g n (permB σ v) = Tsp g n v := by
  simp only [Tsp, Asp, permB_a, Bsp_perm]

end GT
