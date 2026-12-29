import Pi.GLaw
import Pi.GPart
import GFast.Defs
/-! # Theorem G, part 3: the fast tables compute `Tsp`

For `n ≤ 124` and any `P`, `g`, the entry `dotW (arowAt u ta) (bcolAt u tb)` of the table of `u` is, in `ZMod P`,
the character sum `Tsp g n v` of the vector `v = u + 25 (digits of ta, tb)` (`entry_eq`): the cores in the box
`[-9, 9]⁴` are all the cores of size `≤ 124` (`cset_eq`), `p(k)` comes from `card_partition`, and the chain of
truncated convolutions is the sum over the compositions (`chain_spec`). -/
namespace GT

open Finset GF

/-! ## Arrays and loops -/

lemma tab_getD {n i : ℕ} (f : ℕ → ℕ) (h : i < n) : (tab n f).getD i 0 = f i := by
  simp [tab, Array.getD_eq_getD_getElem?, h]

lemma sumTo_eq (f : ℕ → ℕ) (k acc : ℕ) : sumTo f k acc = acc + ∑ i ∈ range k, f i := by
  induction k generalizing acc with
  | zero => simp [sumTo]
  | succ k ih => rw [sumTo, ih, sum_range_succ]; ring

lemma foldl_sum {α : Type*} (f : α → ℕ) (L : List α) (acc : ℕ) :
    L.foldl (fun a c => a + f c) acc = acc + (L.map f).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons c L ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

variable {P : ℕ}

lemma cast_mod (a : ℕ) : (((a % P : ℕ)) : ZMod P) = (a : ZMod P) := ZMod.natCast_mod a P

/-! ## The cores of size `≤ 124` -/

def toC4 (c : GF.C) : Pi.C4 := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩

lemma toC4_inj : Function.Injective toC4 := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [toC4, Pi.C4.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

lemma s2_eq (c : GF.C) : s2 c = Pi.size2 (toC4 c) := rfl

lemma bx_nodup : bx.Nodup := by
  unfold bx
  exact (List.nodup_range).map (fun a b h => by simpa using h)

lemma mem_bx {x : ℤ} : x ∈ bx ↔ -9 ≤ x ∧ x ≤ 9 := by
  unfold bx
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨(x + 9).toNat, by omega, by omega⟩

lemma allBox_eq : allBox = bx ×ˢ (bx ×ˢ (bx ×ˢ bx)) := by
  simp only [allBox, lprod]; rfl

lemma allBox_nodup : allBox.Nodup := by
  rw [allBox_eq]
  exact bx_nodup.product (bx_nodup.product (bx_nodup.product bx_nodup))

lemma mem_allBox {c : GF.C} : c ∈ allBox ↔ (-9 ≤ c.1 ∧ c.1 ≤ 9) ∧ (-9 ≤ c.2.1 ∧ c.2.1 ≤ 9) ∧
    (-9 ≤ c.2.2.1 ∧ c.2.2.1 ≤ 9) ∧ (-9 ≤ c.2.2.2 ∧ c.2.2.2 ≤ 9) := by
  obtain ⟨a, b, c, d⟩ := c
  simp only [allBox_eq, List.mem_product, mem_bx]

/-- A core of size `N ≤ 124` has its charges in `[-9, 9]`. -/
lemma box_of_size2 {m : Pi.C4} {N : ℕ} (hN : N ≤ 124) (h : Pi.size2 m = 2 * N) :
    (-9 ≤ m.c1 ∧ m.c1 ≤ 9) ∧ (-9 ≤ m.c2 ∧ m.c2 ≤ 9) ∧ (-9 ≤ m.c3 ∧ m.c3 ≤ 9) ∧ (-9 ≤ m.c4 ∧ m.c4 ≤ 9) := by
  obtain ⟨a, b, c, d⟩ := m
  simp only [Pi.size2] at h
  have hN' : (N : ℤ) ≤ 124 := by exact_mod_cast hN
  have s := sq_nonneg (a + b + c + d)
  have ha := sq_nonneg (5 * a + 1); have hb := sq_nonneg (5 * b + 2)
  have hc := sq_nonneg (5 * c + 3); have hd := sq_nonneg (5 * d + 4)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

lemma cset_sum {R : Type*} [AddCommMonoid R] {N : ℕ} (hN : N ≤ 124) (F : Pi.C4 → R) :
    ∑ c ∈ cset N, F c = ((coresL N).map (fun c => F (toC4 c))).sum := by
  have hnd : ((coresL N).map toC4).Nodup := (allBox_nodup.filter _).map toC4_inj
  have e : cset N = ((coresL N).map toC4).toFinset := by
    ext m
    rw [mem_cset, List.mem_toFinset, List.mem_map]
    constructor
    · intro h
      refine ⟨(m.c1, m.c2, m.c3, m.c4), ?_, rfl⟩
      rw [coresL, List.mem_filter, mem_allBox]
      refine ⟨box_of_size2 hN h, ?_⟩
      simp only [beq_iff_eq, s2_eq]
      exact h
    · rintro ⟨c, hc, rfl⟩
      rw [coresL, List.mem_filter] at hc
      simpa [s2_eq] using hc.2
  rw [e, List.sum_toFinset _ hnd, List.map_map]
  rfl

/-! ## The `A`-row -/

lemma ea_lt (x0 x1 x2 x3 : ℕ) (c : GF.C) : ea x0 x1 x2 x3 c < 125 := by
  unfold ea; omega

/-- The `a`-part of a vector, from four naturals. -/
lemma ea_val (v : Fin 9 → ZMod 125) (x0 x1 x2 x3 : ℕ) (h0 : v 0 = x0) (h1 : v 1 = x1) (h2 : v 2 = x2)
    (h3 : v 3 = x3) (c : GF.C) : ea x0 x1 x2 x3 c = (adot v (toC4 c)).val := by
  have e : adot v (toC4 c) = (((x0 : ℤ) * c.1 + (x1 : ℤ) * c.2.1 + (x2 : ℤ) * c.2.2.1 + (x3 : ℤ) * c.2.2.2 : ℤ) :
      ZMod 125) := by
    simp only [adot, toC4, h0, h1, h2, h3]; push_cast; ring
  rw [e]
  have := ZMod.val_intCast (n := 125) ((x0 : ℤ) * c.1 + (x1 : ℤ) * c.2.1 + (x2 : ℤ) * c.2.2.1 + (x3 : ℤ) * c.2.2.2)
  unfold ea
  omega

variable (g : ℕ)

lemma gpow_getD (e : ℕ) (he : e < 125) : ((gpow P g).getD e 0 : ZMod P) = (g : ZMod P) ^ e := by
  rw [gpow, tab_getD _ he, cast_mod]; push_cast; rfl

lemma mkCtx_gp (n : ℕ) : (mkCtx n P g).gp = gpow P g := by simp only [mkCtx]

lemma mkCtx_pk (n : ℕ) : (mkCtx n P g).pk = tab 25 (fun k => pvalF.getD k 0 % P) := by simp only [mkCtx]

lemma arow_spec (n : ℕ) (hn : n ≤ 124) (v : Fin 9 → ZMod 125) (x0 x1 x2 x3 : ℕ) (h0 : v 0 = x0) (h1 : v 1 = x1)
    (h2 : v 2 = x2) (h3 : v 3 = x3) (w : ℕ) (hw : w ≤ n / 5) :
    ((arow (mkCtx n P g) x0 x1 x2 x3).getD w 0 : ZMod P) = Asp (g : ZMod P) v (n - 5 * w) := by
  rw [arow, tab_getD _ (by simp [mkCtx]; omega), aval, show (mkCtx n P g).P = P from rfl, cast_mod, foldl_sum, zero_add, Asp,
    cset_sum (by omega)]
  have ecl : (mkCtx n P g).cl.getD w [] = coresL (n - 5 * w) := by
    simp [mkCtx, Array.getD_eq_getD_getElem?, show w < n / 5 + 1 by omega]
  rw [ecl, Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp]
  rw [mkCtx_gp, gpow_getD g _ (ea_lt _ _ _ _ _), ea_val v x0 x1 x2 x3 h0 h1 h2 h3]

/-! ## The `B`-column -/

lemma conv_getD (K : Ctx) (A B : Array ℕ) (j : ℕ) (hj : j ≤ K.W) :
    ((conv K A B).getD j 0 : ZMod K.P) = ∑ i ∈ range (j + 1), (A.getD i 0 : ZMod K.P) * (B.getD (j - i) 0) := by
  rw [conv, tab_getD _ (by omega), cast_mod, sumTo_eq, zero_add]
  push_cast; rfl

/-- Sums over the compositions of `j` into `k + 1` parts, by the first part. -/
lemma sum_adt_succ {M : Type*} [AddCommMonoid M] (k j : ℕ) (f : (Fin (k + 1) → ℕ) → M) :
    ∑ m ∈ Finset.Nat.antidiagonalTuple (k + 1) j, f m =
      ∑ i ∈ range (j + 1), ∑ m ∈ Finset.Nat.antidiagonalTuple k (j - i), f (Fin.cons i m) := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun p => ∑ m ∈ Finset.Nat.antidiagonalTuple k p.2, f (Fin.cons p.1 m)),
    Finset.sum_sigma' (HasAntidiagonal.antidiagonal j) (fun p => Finset.Nat.antidiagonalTuple k p.2)
      (fun p m => f (Fin.cons p.1 m))]
  refine sum_nbij' (fun m => ⟨(m 0, j - m 0), Fin.tail m⟩) (fun p => Fin.cons p.1.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hm
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple, Fin.tail]
    omega
  · intro p hp
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hp
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  · intro m _; exact Fin.cons_self_tail m
  · intro p hp
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨⟨a, b⟩, q⟩ := p
    simp only [Fin.cons_zero, Fin.tail_cons, Sigma.mk.injEq, Prod.mk.injEq, true_and, heq_eq_eq, and_true]
    simp only at hp; omega
  · intro m _; simp [Fin.cons_self_tail]

lemma delta_getD (K : Ctx) (j : ℕ) (hj : j ≤ K.W) :
    ((delta K).getD j 0 : ZMod K.P) = if j = 0 then 1 else 0 := by
  rw [delta, tab_getD _ (by omega)]; split_ifs <;> simp

/-- **The chain of convolutions is the sum over the compositions.** -/
lemma chain_spec (K : Ctx) : ∀ (L : List (Array ℕ)) (j : ℕ), j ≤ K.W →
    ((chain K L).getD j 0 : ZMod K.P) =
      ∑ m ∈ Finset.Nat.antidiagonalTuple L.length j, ∏ r : Fin L.length, ((L.getD r #[]).getD (m r) 0 : ZMod K.P)
  | [], j, hj => by
    rw [chain, delta_getD K j hj]
    rcases j with _ | j
    · simp
    · simp
  | A :: L, j, hj => by
    rw [chain, conv_getD K _ _ j hj, List.length_cons, sum_adt_succ]
    refine sum_congr rfl (fun i hi => ?_)
    rw [chain_spec K L (j - i) (by omega), mul_sum]
    refine sum_congr rfl (fun m _ => ?_)
    rw [Fin.prod_univ_succ]
    simp

lemma pk_getD (n : ℕ) (k : ℕ) (hk : k < 25) :
    ((mkCtx n P g).pk.getD k 0 : ZMod P) = (Fintype.card k.Partition : ZMod P) := by
  rw [mkCtx_pk, tab_getD _ hk, cast_mod,
    card_partition k hk, show pvalF = pval from rfl]

lemma poly_getD (n : ℕ) (hn : n ≤ 124) (y k : ℕ) (hk : k ≤ n / 5) :
    ((poly (mkCtx n P g) y).getD k 0 : ZMod P) =
      (Fintype.card k.Partition : ZMod P) * (g : ZMod P) ^ (y * k % 125) := by
  rw [poly, tab_getD _ (by simp [mkCtx]; omega), show (mkCtx n P g).P = P from rfl, cast_mod]
  push_cast
  rw [pk_getD g n k (by omega), mkCtx_gp, gpow_getD g _ (Nat.mod_lt _ (by norm_num))]

lemma pow_sum_val {R : Type*} [CommMonoid R] {h : R} (hh : h ^ 125 = 1) (s : Finset (Fin 5)) (x : Fin 5 → ZMod 125) :
    h ^ (∑ r ∈ s, x r).val = ∏ r ∈ s, h ^ (x r).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have key : ∀ t, h ^ (t % 125) = h ^ t := fun t => by
      conv_rhs => rw [← Nat.mod_add_div t 125, pow_add, pow_mul, hh, one_pow, mul_one]
    rw [sum_insert ha, prod_insert ha, ZMod.val_add, ← ih, key, pow_add]

lemma bcol_spec (n : ℕ) (hn : n ≤ 124) (hg : (g : ZMod P) ^ 125 = 1) (v : Fin 9 → ZMod 125) (y : Fin 5 → ℕ)
    (hy : ∀ r, v (Fin.natAdd 4 r) = y r) (w : ℕ) (hw : w ≤ n / 5) :
    ((bcol (mkCtx n P g) (y 0) (y 1) (y 2) (y 3) (y 4)).getD w 0 : ZMod P) = Bsp (g : ZMod P) v w := by
  have hW : w ≤ (mkCtx n P g).W := by simp [mkCtx]; exact hw
  have hc : ((chain (mkCtx n P g) [poly (mkCtx n P g) (y 0), poly (mkCtx n P g) (y 1), poly (mkCtx n P g) (y 2),
      poly (mkCtx n P g) (y 3), poly (mkCtx n P g) (y 4)]).getD w 0 : ZMod P) =
      ∑ m ∈ Finset.Nat.antidiagonalTuple 5 w, ∏ r : Fin 5, (([poly (mkCtx n P g) (y 0), poly (mkCtx n P g) (y 1),
        poly (mkCtx n P g) (y 2), poly (mkCtx n P g) (y 3), poly (mkCtx n P g) (y 4)].getD r #[]).getD (m r) 0 : ZMod P) :=
    chain_spec _ _ w hW
  rw [bcol, hc, Bsp]
  refine sum_congr rfl (fun m hm => ?_)
  rw [Finset.Nat.mem_antidiagonalTuple] at hm
  have hmr : ∀ r, m r ≤ n / 5 := fun r => by
    have h1 := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ r)
    have h2 : ∑ x ∈ univ, m x = w := hm
    omega
  have e1 : ∀ r : Fin 5, (([poly (mkCtx n P g) (y 0), poly (mkCtx n P g) (y 1), poly (mkCtx n P g) (y 2),
      poly (mkCtx n P g) (y 3), poly (mkCtx n P g) (y 4)].getD r #[]).getD (m r) 0 : ZMod P) =
      (Fintype.card (m r).Partition : ZMod P) * (g : ZMod P) ^ (y r * m r % 125) := by
    intro r
    fin_cases r <;> simp only [List.getD] <;> exact poly_getD g n hn _ _ (hmr _)
  rw [Fintype.prod_congr _ _ e1, prod_mul_distrib, bdot]
  congr 1
  rw [pow_sum_val hg]
  refine Fintype.prod_congr _ _ (fun r => ?_)
  rw [hy r, show ((y r : ZMod 125) * (m r : ZMod 125)) = ((y r * m r : ℕ) : ZMod 125) by push_cast; ring,
    ZMod.val_natCast]

/-! ## The entry -/

lemma dotW_spec (K : Ctx) (A B : Array ℕ) :
    ((dotW K A B : ℕ) : ZMod K.P) = ∑ w ∈ range (K.W + 1), (A.getD w 0 : ZMod K.P) * (B.getD w 0) := by
  rw [dotW, cast_mod, sumTo_eq, zero_add]; push_cast; rfl

/-- The vector `u + 25 (digits of ta, tb)`. -/
def vecOf (u : Array ℕ) (ta tb : ℕ) : Fin 9 → ZMod 125 := fun j => ((addv u 25 ta tb).getD j 0 : ZMod 125)

lemma vecOf_apply (u : Array ℕ) (ta tb : ℕ) (j : Fin 9) :
    vecOf u ta tb j = ((u.getD j 0 + 25 * (if j.val < 4 then dig ta j else dig tb (j - 4)) : ℕ) : ZMod 125) := by
  rw [vecOf, addv, tab_getD _ j.2, dv, tab_getD _ j.2]

/-- **The entry of the table of `u` at `(ta, tb)` is `T(u + 25 t)`.** -/
theorem entry_eq (n : ℕ) (hn : n ≤ 124) (hg : (g : ZMod P) ^ 125 = 1) (u : Array ℕ) (ta tb : ℕ) :
    ((dotW (mkCtx n P g) (arowAt (mkCtx n P g) u ta) (bcolAt (mkCtx n P g) u tb) : ℕ) : ZMod P) =
      Tsp (g : ZMod P) n (vecOf u ta tb) := by
  have hd : ((dotW (mkCtx n P g) (arowAt (mkCtx n P g) u ta) (bcolAt (mkCtx n P g) u tb) : ℕ) : ZMod P) =
      ∑ w ∈ range (n / 5 + 1), ((arowAt (mkCtx n P g) u ta).getD w 0 : ZMod P) *
        ((bcolAt (mkCtx n P g) u tb).getD w 0 : ZMod P) := dotW_spec (mkCtx n P g) _ _
  rw [hd, Tsp]
  refine sum_congr rfl (fun w hw => ?_)
  rw [mem_range] at hw
  rw [arowAt, arow_spec g n hn (vecOf u ta tb) _ _ _ _ (by rw [vecOf_apply]; rfl) (by rw [vecOf_apply]; rfl)
    (by rw [vecOf_apply]; rfl) (by rw [vecOf_apply]; rfl) w (by omega)]
  congr 1
  rw [bcolAt]
  exact bcol_spec g n hn hg (vecOf u ta tb) (fun r => u.getD (4 + r) 0 + 25 * dig tb r)
    (fun r => by rw [vecOf_apply]; fin_cases r <;> rfl) w (by omega)

end GT
