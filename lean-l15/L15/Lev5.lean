import Mathlib
import L15.Gen
import L15.Equi
import L15.Assemble
import L15Fast.Lev5
/-! # L15, level 5: the tables of `tables5` are character sums over the partitions -/
namespace L15
open Finset

theorem vec_reverse (s : St) (ys : List ℕ) : vec s ys.reverse = vec s ys := by
  simp only [vec, List.countP_reverse]

/-- The fifteen statistics read by the fold are `S`. -/
theorem fold_S (l : List ℕ) : vec (l.foldl step st0) (l.reverse ++ []) = S l := by
  rw [List.append_nil, vec_reverse]; rfl

theorem tables5_eq (n : ℕ) (dd js : List ℕ) (cs : Array (List ℕ)) :
    tables5 n dd js cs = ((gen n n n).map S).foldl (stepT Qp cs.size (fun v _ => ix12 dd v) (wt3 js cs))
      (Array.replicate cs.size (Array.replicate (5 ^ dd.length) 0)) := by
  rw [tables5, foldGen_eq, List.foldl_map]
  congr 1
  funext acc l
  rw [fold_S]
  rfl

theorem ix12_lt (dd : List ℕ) (v : Array ℤ) : ix12 dd v < 5 ^ dd.length := by
  induction dd with
  | nil => simp [ix12]
  | cons k dd ih =>
    simp only [ix12, List.foldr_cons, List.length_cons, pow_succ] at *
    have : r5 v k < 5 := by simp only [r5]; omega
    omega

theorem wp5_spec : ∀ e < 5, wp5.getD e 0 = w5 ^ e % Qp := by decide

theorem w5_pow5 : w5 ^ 5 % Qp = 1 % Qp := by decide

/-- **Level 5, entry `b` of the DFT of chunk `t`**, as a character sum over the partitions of `n`. -/
theorem lev5_entry (n : ℕ) (dd js : List ℕ) (cs : Array (List ℕ)) (t : ℕ) (ht : t < cs.size) (b : ℕ)
    (hb : b < 5 ^ dd.length) :
    (((fft Qp wp5 dd.length ((tables5 n dd js cs).getD t #[])).getD b 0 : ℕ) : ZMod Qp) =
      ((gen n n n).map (fun l => (wt3 js cs (S l) t : ZMod Qp) * (w5 : ZMod Qp) ^ dot dd.length b (ix12 dd (S l)))).sum := by
  rw [tables5_eq, fft_table_entry Qp w5 cs.size dd.length wp5 (by decide) wp5_spec w5_pow5 (ix12 dd) (wt3 js cs)
    ((gen n n n).map S) (fun a _ => ix12_lt dd a) t ht b hb, List.map_map]
  rfl

/-- The chunk coordinates and the ten DFT coordinates of level 5 (`12, 13` are removed by the relations). -/
def js5 : List ℕ := [0, 1, 2]
def dd5 : List ℕ := [3, 4, 5, 6, 7, 8, 9, 10, 11, 14]

/-- The exponent vector of chunk `c` and DFT index `b`: `c` on `0, 1, 2`, the digits of `b` on `dd5`, `0` on 12, 13. -/
def alpha (c : List ℕ) (b : ℕ) (k : Fin 15) : ℕ :=
  if k.val < 3 then c.getD k.val 0
  else if k.val < 12 then (b / 5 ^ (k.val - 3)) % 5
  else if k.val = 14 then (b / 5 ^ 9) % 5 else 0

theorem r5_lt (v : Array ℤ) (k : ℕ) : r5 v k < 5 := by simp only [r5]; omega

/-- The exponent of the weight times the DFT kernel is `Σ_k alpha_k · (S_k mod 5)`. -/
theorem exp5 (c : List ℕ) (hc : c.length = 3) (b : ℕ) (v : Array ℤ) :
    (List.zipWith (fun j x => x * r5 v j) js5 c).sum + dot dd5.length b (ix12 dd5 v) =
      ∑ k : Fin 15, alpha c b k * r5 v k := by
  match c, hc with
  | [c0, c1, c2], _ =>
    have h5 : ∀ x, (x / 5) / 5 = x / 5 ^ 2 ∧ x / 5 ^ 2 / 5 = x / 5 ^ 3 ∧ x / 5 ^ 3 / 5 = x / 5 ^ 4 ∧
        x / 5 ^ 4 / 5 = x / 5 ^ 5 ∧ x / 5 ^ 5 / 5 = x / 5 ^ 6 ∧ x / 5 ^ 6 / 5 = x / 5 ^ 7 ∧
        x / 5 ^ 7 / 5 = x / 5 ^ 8 ∧ x / 5 ^ 8 / 5 = x / 5 ^ 9 := by
      intro x; simp only [Nat.div_div_eq_div_mul]; norm_num
    simp only [js5, dd5, List.zipWith, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, ix12,
      List.foldr_cons, List.foldr_nil, dot, Fin.sum_univ_succ, Fin.sum_univ_zero, alpha]
    simp only [Fin.val_zero, Fin.val_succ, (h5 b).1, (h5 b).2.1, (h5 b).2.2.1, (h5 b).2.2.2.1, (h5 b).2.2.2.2.1,
      (h5 b).2.2.2.2.2.1, (h5 b).2.2.2.2.2.2.1, (h5 b).2.2.2.2.2.2.2]
    have hr : ∀ k, (r5 v k + 5 * 0) % 5 = r5 v k ∧ (r5 v k + 5 * 0) / 5 = 0 := fun k => by
      have := r5_lt v k; omega
    have hr' : ∀ k x, (r5 v k + 5 * x) % 5 = r5 v k ∧ (r5 v k + 5 * x) / 5 = x := fun k x => by
      have := r5_lt v k; omega
    simp only [hr', Nat.mul_zero, Nat.add_zero, Nat.zero_div, Nat.mod_self]
    norm_num
    rw [Nat.mod_eq_of_lt (r5_lt v 14)]
    ring

/-- The linear statistic `a · S`. -/
def sa (a : Fin 15 → ℤ) (l : List ℕ) : ℤ := ∑ k : Fin 15, a k * (S l).getD k.val 0

/-- The partitions of `n`. -/
def Pn (n : ℕ) : Finset (List ℕ) := (gen n n n).toFinset

theorem g125_pow : (g125 : ZMod Qp) ^ 125 = 1 := by
  have h : g125 ^ 125 % Qp = 1 % Qp := by decide
  have := (ZMod.natCast_eq_natCast_iff' (g125 ^ 125) 1 Qp).mpr h; push_cast at this; exact this

theorem w5_cast : (w5 : ZMod Qp) = (g125 : ZMod Qp) ^ 25 := by
  rw [w5, ZMod.natCast_mod]; push_cast; rfl

theorem sum_g_25 : (∑ r ∈ range 125, g125 ^ ((25 * r) % 125)) % Qp = 0 := by native_decide

theorem pow_g_emod (z : ℤ) (m : ℕ) (h : z ≡ m [ZMOD 125]) :
    (g125 : ZMod Qp) ^ (z % 125).toNat = (g125 : ZMod Qp) ^ m := by
  have h1 : (z % 125).toNat = m % 125 := by
    have := h; rw [Int.ModEq] at this; rw [this]; omega
  rw [h1]
  conv_rhs => rw [← Nat.mod_add_div m 125, pow_add, pow_mul, g125_pow, one_pow, mul_one]

theorem sa_mod5 (a : Fin 15 → ℤ) (c : List ℕ) (b : ℕ) (ha : ∀ k, a k ≡ alpha c b k [ZMOD 5]) (l : List ℕ) :
    sa a l ≡ ((∑ k : Fin 15, alpha c b k * r5 (S l) k.val : ℕ) : ℤ) [ZMOD 5] := by
  rw [sa]
  push_cast
  apply Int.ModEq.sum
  intro k _
  apply Int.ModEq.mul (ha k)
  simp only [r5]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  exact (Int.mod_modEq _ _).symm

/-- The level-5 character sum of `a`. -/
def T5 (n : ℕ) (a : Fin 15 → ℤ) : ZMod Qp := ∑ l ∈ Pn n, (g125 : ZMod Qp) ^ (((25 : ℤ) * sa a l) % 125).toNat

/-- **Level 5**: entry `b` of the DFT of chunk `t` is the character sum of every `a ≡ alpha c_t b (mod 5)`. -/
theorem lev5_sum (n : ℕ) (cs : Array (List ℕ)) (t : ℕ) (ht : t < cs.size) (hc : (cs.getD t []).length = 3)
    (b : ℕ) (hb : b < 5 ^ 10) (a : Fin 15 → ℤ) (ha : ∀ k, a k ≡ alpha (cs.getD t []) b k [ZMOD 5]) :
    (((fft Qp wp5 dd5.length ((tables5 n dd5 js5 cs).getD t #[])).getD b 0 : ℕ) : ZMod Qp) = T5 n a := by
  have hw5' : (w5 : ZMod Qp) ^ 5 = 1 := by rw [w5_cast, ← pow_mul, show 25 * 5 = 125 by rfl, g125_pow]
  rw [lev5_entry n dd5 js5 cs t ht b hb, T5, Pn, List.sum_toFinset _ (nodup_gen n n n)]
  congr 1
  apply List.map_congr_left
  intro l _
  have hzip : (wt3 js5 cs (S l) t : ZMod Qp) =
      (w5 : ZMod Qp) ^ (List.zipWith (fun j x => x * r5 (S l) j) js5 (cs.getD t [])).sum := by
    rw [wt3, wp5_spec _ (Nat.mod_lt _ (by norm_num)), ZMod.natCast_mod]
    push_cast
    conv_rhs => rw [← Nat.mod_add_div (List.zipWith (fun j x => x * r5 (S l) j) js5 (cs.getD t [])).sum 5,
      pow_add, pow_mul, hw5', one_pow, mul_one]
  rw [hzip, ← pow_add, exp5 _ hc, w5_cast, ← pow_mul]
  symm
  apply pow_g_emod
  have := sa_mod5 a (cs.getD t []) b ha l
  have h2 := Int.ModEq.mul_left' (c := 25) this
  push_cast at h2 ⊢
  exact h2

theorem entry_zero (n : ℕ) (cs : Array (List ℕ)) (t b : ℕ) (hb : b < 5 ^ 10)
    (h0 : (((fft Qp wp5 dd5.length ((tables5 n dd5 js5 cs).getD t #[])).getD b 0 : ℕ) : ZMod Qp) = 0) :
    (fft Qp wp5 dd5.length ((tables5 n dd5 js5 cs).getD t #[])).getD b 0 = 0 := by
  have hlt : (fft Qp wp5 dd5.length ((tables5 n dd5 js5 cs).getD t #[])).getD b 0 < Qp := by
    rw [fft_spec Qp w5 wp5 wp5_spec w5_pow5 dd5.length _ b hb]
    exact Nat.mod_lt _ (by decide)
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact Nat.eq_zero_of_dvd_of_lt h0 hlt

/-- Equidistribution mod 125 kills the level-5 character sum. -/
theorem T5_zero (n : ℕ) (a : Fin 15 → ℤ) (hE : Equi (sa a) (Pn n)) : T5 n a = 0 := by
  have hz := eval_zero (sa a) (Pn n) g125 25 Qp sum_g_25 hE
  have := (ZMod.natCast_eq_zero_iff _ Qp).mpr (Nat.dvd_of_mod_eq_zero hz)
  push_cast at this; exact this

/-- The two relations mod 5 (`scripts/k13/relcheck.c`). -/
def u1 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 3, 1, 0, 0]
def u2 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 2, 0, 1, 0]

/-- **Relation shift**: if `u₁·S ≡ u₂·S ≡ 2 (mod 5)` on the partitions of `n`, the character sum of `a` is a unit
times the character sum of `a − a₁₂ u₁ − a₁₃ u₂`. -/
theorem T5_rel (n : ℕ) (hrel : ∀ l ∈ Pn n, sa u1 l ≡ 2 [ZMOD 5] ∧ sa u2 l ≡ 2 [ZMOD 5]) (a : Fin 15 → ℤ) :
    T5 n a = (g125 : ZMod Qp) ^ ((50 * (a 12 + a 13)) % 125).toNat *
      T5 n (fun k => a k - a 12 * u1 k - a 13 * u2 k) := by
  rw [T5, T5, mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [← pow_add]
  apply pow_g_emod
  have hs : sa a l = sa (fun k => a k - a 12 * u1 k - a 13 * u2 k) l + a 12 * sa u1 l + a 13 * sa u2 l := by
    simp only [sa, mul_sum]; rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro k _; ring
  obtain ⟨h1, h2⟩ := hrel l hl
  have e1 : (((25 : ℤ) * sa (fun k => a k - a 12 * u1 k - a 13 * u2 k) l) % 125).toNat =
      (((25 : ℤ) * sa (fun k => a k - a 12 * u1 k - a 13 * u2 k) l) % 125 : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  have e2 : (((50 : ℤ) * (a 12 + a 13)) % 125).toNat = (((50 : ℤ) * (a 12 + a 13)) % 125 : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  push_cast
  rw [e1, e2, hs]
  have k1 : 25 * (a 12 * sa u1 l) ≡ 25 * (a 12 * 2) [ZMOD 125] :=
    Int.ModEq.mul_left' (c := 25) (Int.ModEq.mul_left _ h1)
  have k2 : 25 * (a 13 * sa u2 l) ≡ 25 * (a 13 * 2) [ZMOD 125] :=
    Int.ModEq.mul_left' (c := 25) (Int.ModEq.mul_left _ h2)
  have := (Int.ModEq.add (Int.ModEq.add (Int.mod_modEq (25 * sa (fun k => a k - a 12 * u1 k - a 13 * u2 k) l) 125).symm k1) k2)
  calc 25 * (sa (fun k => a k - a 12 * u1 k - a 13 * u2 k) l + a 12 * sa u1 l + a 13 * sa u2 l)
      = 25 * sa (fun k => a k - a 12 * u1 k - a 13 * u2 k) l + 25 * (a 12 * sa u1 l) + 25 * (a 13 * sa u2 l) := by ring
    _ ≡ 25 * sa (fun k => a k - a 12 * u1 k - a 13 * u2 k) l % 125 + 25 * (a 12 * 2) + 25 * (a 13 * 2) [ZMOD 125] := this
    _ ≡ _ [ZMOD 125] := by unfold Int.ModEq; omega

theorem g_pow_cancel (m : ℕ) (x : ZMod Qp) (h : (g125 : ZMod Qp) ^ m * x = 0) : x = 0 := by
  have hu : (g125 : ZMod Qp) ^ (124 * m) * (g125 : ZMod Qp) ^ m = 1 := by
    rw [← pow_add, show 124 * m + m = 125 * m by ring, pow_mul, g125_pow, one_pow]
  calc x = ((g125 : ZMod Qp) ^ (124 * m) * (g125 : ZMod Qp) ^ m) * x := by rw [hu, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

/-- **Level 5 with the relations**: a nonzero DFT entry excludes every `a` whose reduction
`a − a₁₂ u₁ − a₁₃ u₂` is `≡ alpha c_t b (mod 5)`. -/
theorem lev5_noequi (n : ℕ) (hrel : ∀ l ∈ Pn n, sa u1 l ≡ 2 [ZMOD 5] ∧ sa u2 l ≡ 2 [ZMOD 5])
    (cs : Array (List ℕ)) (t : ℕ) (ht : t < cs.size) (hc : (cs.getD t []).length = 3)
    (b : ℕ) (hb : b < 5 ^ 10) (a : Fin 15 → ℤ)
    (ha : ∀ k, a k - a 12 * u1 k - a 13 * u2 k ≡ alpha (cs.getD t []) b k [ZMOD 5])
    (hT : (fft Qp wp5 dd5.length ((tables5 n dd5 js5 cs).getD t #[])).getD b 0 ≠ 0) :
    ¬ Equi (sa a) (Pn n) := by
  intro hE
  apply hT
  apply entry_zero n cs t b hb
  rw [lev5_sum n cs t ht hc b hb _ ha]
  have h0 := T5_zero n a hE
  rw [T5_rel n hrel a] at h0
  exact g_pow_cancel _ _ h0

theorem foldl_and {β : Type} (p : β → Bool) : ∀ (L : List β) (b : Bool),
    L.foldl (fun acc x => acc && p x) b = (b && L.all p)
  | [], b => by simp
  | x :: L, b => by rw [List.foldl_cons, foldl_and p L, List.all_cons, Bool.and_assoc]

theorem r5_modEq (v : Array ℤ) (k : ℕ) : v.getD k 0 ≡ (r5 v k : ℤ) [ZMOD 5] := by
  simp only [r5]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  exact (Int.mod_modEq _ _).symm

/-- **The relations**, from the computed check. -/
theorem rel_of_relOK (n : ℕ) (h : relOK n = true) :
    ∀ l ∈ Pn n, sa u1 l ≡ 2 [ZMOD 5] ∧ sa u2 l ≡ 2 [ZMOD 5] := by
  intro l hl
  rw [Pn, List.mem_toFinset] at hl
  rw [relOK, foldGen_eq] at h
  simp only [fold_S] at h
  rw [foldl_and (fun l => relv (S l)), Bool.true_and, List.all_eq_true] at h
  have hv := h l hl
  simp only [relv, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨h1, h2⟩ := hv
  have m8 := r5_modEq (S l) 8; have m9 := r5_modEq (S l) 9; have m10 := r5_modEq (S l) 10
  have m11 := r5_modEq (S l) 11; have m12 := r5_modEq (S l) 12; have m13 := r5_modEq (S l) 13
  simp only [sa, u1, u2, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [Int.ModEq] at m8 m9 m10 m11 m12 m13 ⊢
  constructor <;> omega

/-- Base-5 number with digits `ds` (lowest first). -/
def digitsVal (ds : List ℕ) : ℕ := ds.foldr (fun d acc => d + 5 * acc) 0

theorem digitsVal_lt : ∀ ds : List ℕ, (∀ d ∈ ds, d < 5) → digitsVal ds < 5 ^ ds.length
  | [], _ => by simp [digitsVal]
  | d :: ds, h => by
    have h1 := h d (by simp)
    have h2 := digitsVal_lt ds (fun x hx => h x (by simp [hx]))
    simp only [digitsVal, List.foldr_cons, List.length_cons, pow_succ] at *
    nlinarith

theorem digitsVal_digit : ∀ ds : List ℕ, (∀ d ∈ ds, d < 5) → ∀ i, (digitsVal ds / 5 ^ i) % 5 = ds.getD i 0
  | [], _, i => by simp [digitsVal]
  | d :: ds, h, 0 => by
    have h1 := h d (by simp)
    simp only [digitsVal, List.foldr_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
    omega
  | d :: ds, h, i + 1 => by
    have h1 := h d (by simp)
    have := digitsVal_digit ds (fun x hx => h x (by simp [hx])) i
    simp only [digitsVal, List.foldr_cons, List.getD_cons_succ] at *
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show (d + 5 * ds.foldr (fun d acc => d + 5 * acc) 0) / 5 =
      ds.foldr (fun d acc => d + 5 * acc) 0 by omega]
    exact this

theorem cs5_len : ∀ t < 32, (cs5.getD t []).length = 3 := by decide

theorem cs5_size : cs5.size = 32 := by decide

/-- Every triple mod 5 is a unit multiple of one of the 32 chunks. -/
theorem chunk_norm : ∀ x0 x1 x2 : Fin 5, ∃ t < 32, ∃ v ∈ [1, 2, 3, 4],
    (v * x0.val) % 5 = (cs5.getD t []).getD 0 0 ∧ (v * x1.val) % 5 = (cs5.getD t []).getD 1 0 ∧
    (v * x2.val) % 5 = (cs5.getD t []).getD 2 0 := by decide

/-- The reduced vector `v·a − v a₁₂ u₁ − v a₁₃ u₂`, coordinate `k`, mod 5. -/
def redv (a : Fin 15 → ℤ) (v : ℤ) (k : Fin 15) : ℕ := ((v * a k - v * a 12 * u1 k - v * a 13 * u2 k) % 5).toNat

/-- The DFT index of `a` scaled by `v`. -/
def bOf (a : Fin 15 → ℤ) (v : ℤ) : ℕ := digitsVal ([3, 4, 5, 6, 7, 8, 9, 10, 11, 14].map (fun k : Fin 15 => redv a v k))

theorem tables5_dd (n : ℕ) : tables5 n dd5' [0, 1, 2] cs5 = tables5 n dd5 js5 cs5 := rfl

theorem unit_v (v : ℕ) (hv : v ∈ [1, 2, 3, 4]) : IsUnit (((v : ℤ)) : ZMod 125) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact IsUnit.of_mul_eq_one (1 : ZMod 125) (by decide)
  · exact IsUnit.of_mul_eq_one (63 : ZMod 125) (by decide)
  · exact IsUnit.of_mul_eq_one (42 : ZMod 125) (by decide)
  · exact IsUnit.of_mul_eq_one (94 : ZMod 125) (by decide)

/-- **Level 5, final form.** If `a · S` is equidistributed mod 125 on the partitions of `n`, the scaled reduced
vector of `a` is one of the listed zeros, and it is `alpha` of that zero mod 5. -/
theorem lev5_final (n : ℕ) (hrel : relOK n = true) (Z : List (ℕ × ℕ)) (hcert : cert5 n Z = true)
    (a : Fin 15 → ℤ) (hE : Equi (sa a) (Pn n)) :
    ∃ t < 32, ∃ v ∈ ([1, 2, 3, 4] : List ℕ), (t, bOf a (v : ℤ)) ∈ Z ∧
      ∀ k : Fin 15, (v : ℤ) * a k - (v : ℤ) * a 12 * u1 k - (v : ℤ) * a 13 * u2 k ≡
        alpha (cs5.getD t []) (bOf a v) k [ZMOD 5] := by
  obtain ⟨t, ht, v, hv, h0, h1, h2⟩ := chunk_norm ⟨(a 0 % 5).toNat, by omega⟩ ⟨(a 1 % 5).toNat, by omega⟩
    ⟨(a 2 % 5).toNat, by omega⟩
  have hb : bOf a v < 5 ^ 10 := by
    have := digitsVal_lt ([3, 4, 5, 6, 7, 8, 9, 10, 11, 14].map (fun k : Fin 15 => redv a v k))
      (by intro d hd; simp only [List.mem_map] at hd; obtain ⟨k, -, rfl⟩ := hd; simp only [redv]; omega)
    simpa [bOf] using this
  have hcong : ∀ k : Fin 15, (v : ℤ) * a k - (v : ℤ) * a 12 * u1 k - (v : ℤ) * a 13 * u2 k ≡
      alpha (cs5.getD t []) (bOf a v) k [ZMOD 5] := by
    have hdig : ∀ i, (bOf a v / 5 ^ i) % 5 =
        ([3, 4, 5, 6, 7, 8, 9, 10, 11, 14].map (fun k : Fin 15 => redv a v k)).getD i 0 :=
      digitsVal_digit _ (by intro d hd; simp only [List.mem_map] at hd; obtain ⟨k, -, rfl⟩ := hd; simp only [redv]; omega)
    have hr : ∀ k : Fin 15, (v : ℤ) * a k - (v : ℤ) * a 12 * u1 k - (v : ℤ) * a 13 * u2 k ≡ (redv a v k : ℤ) [ZMOD 5] :=
      fun k => by simp only [redv]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]; exact (Int.mod_modEq _ _).symm
    have hx : ∀ k : Fin 15, (v : ℤ) * a k ≡ ((v * (a k % 5).toNat % 5 : ℕ) : ℤ) [ZMOD 5] := fun k => by
      push_cast; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
      exact ((Int.ModEq.mul_left _ (Int.mod_modEq (a k) 5)).symm).trans (Int.mod_modEq _ _).symm
    intro k
    fin_cases k
    · change (v : ℤ) * a 0 - (v : ℤ) * a 12 * u1 0 - (v : ℤ) * a 13 * u2 0 ≡ ((alpha (cs5.getD t []) (bOf a v) 0 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 0 = (cs5.getD t []).getD 0 0 := rfl
      rw [e, ← h0]
      have := hx 0
      simp only [u1, u2, Matrix.cons_val, mul_zero, sub_zero] at this ⊢
      exact this
    · change (v : ℤ) * a 1 - (v : ℤ) * a 12 * u1 1 - (v : ℤ) * a 13 * u2 1 ≡ ((alpha (cs5.getD t []) (bOf a v) 1 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 1 = (cs5.getD t []).getD 1 0 := rfl
      rw [e, ← h1]
      have := hx 1
      simp only [u1, u2, Matrix.cons_val, mul_zero, sub_zero] at this ⊢
      exact this
    · change (v : ℤ) * a 2 - (v : ℤ) * a 12 * u1 2 - (v : ℤ) * a 13 * u2 2 ≡ ((alpha (cs5.getD t []) (bOf a v) 2 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 2 = (cs5.getD t []).getD 2 0 := rfl
      rw [e, ← h2]
      have := hx 2
      simp only [u1, u2, Matrix.cons_val, mul_zero, sub_zero] at this ⊢
      exact this
    · change (v : ℤ) * a 3 - (v : ℤ) * a 12 * u1 3 - (v : ℤ) * a 13 * u2 3 ≡ ((alpha (cs5.getD t []) (bOf a v) 3 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 3 = (bOf a v / 5 ^ 0) % 5 := rfl
      rw [e, hdig 0]
      exact hr 3
    · change (v : ℤ) * a 4 - (v : ℤ) * a 12 * u1 4 - (v : ℤ) * a 13 * u2 4 ≡ ((alpha (cs5.getD t []) (bOf a v) 4 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 4 = (bOf a v / 5 ^ 1) % 5 := rfl
      rw [e, hdig 1]
      exact hr 4
    · change (v : ℤ) * a 5 - (v : ℤ) * a 12 * u1 5 - (v : ℤ) * a 13 * u2 5 ≡ ((alpha (cs5.getD t []) (bOf a v) 5 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 5 = (bOf a v / 5 ^ 2) % 5 := rfl
      rw [e, hdig 2]
      exact hr 5
    · change (v : ℤ) * a 6 - (v : ℤ) * a 12 * u1 6 - (v : ℤ) * a 13 * u2 6 ≡ ((alpha (cs5.getD t []) (bOf a v) 6 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 6 = (bOf a v / 5 ^ 3) % 5 := rfl
      rw [e, hdig 3]
      exact hr 6
    · change (v : ℤ) * a 7 - (v : ℤ) * a 12 * u1 7 - (v : ℤ) * a 13 * u2 7 ≡ ((alpha (cs5.getD t []) (bOf a v) 7 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 7 = (bOf a v / 5 ^ 4) % 5 := rfl
      rw [e, hdig 4]
      exact hr 7
    · change (v : ℤ) * a 8 - (v : ℤ) * a 12 * u1 8 - (v : ℤ) * a 13 * u2 8 ≡ ((alpha (cs5.getD t []) (bOf a v) 8 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 8 = (bOf a v / 5 ^ 5) % 5 := rfl
      rw [e, hdig 5]
      exact hr 8
    · change (v : ℤ) * a 9 - (v : ℤ) * a 12 * u1 9 - (v : ℤ) * a 13 * u2 9 ≡ ((alpha (cs5.getD t []) (bOf a v) 9 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 9 = (bOf a v / 5 ^ 6) % 5 := rfl
      rw [e, hdig 6]
      exact hr 9
    · change (v : ℤ) * a 10 - (v : ℤ) * a 12 * u1 10 - (v : ℤ) * a 13 * u2 10 ≡ ((alpha (cs5.getD t []) (bOf a v) 10 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 10 = (bOf a v / 5 ^ 7) % 5 := rfl
      rw [e, hdig 7]
      exact hr 10
    · change (v : ℤ) * a 11 - (v : ℤ) * a 12 * u1 11 - (v : ℤ) * a 13 * u2 11 ≡ ((alpha (cs5.getD t []) (bOf a v) 11 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 11 = (bOf a v / 5 ^ 8) % 5 := rfl
      rw [e, hdig 8]
      exact hr 11
    · change (v : ℤ) * a 12 - (v : ℤ) * a 12 * u1 12 - (v : ℤ) * a 13 * u2 12 ≡ ((alpha (cs5.getD t []) (bOf a v) 12 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 12 = 0 := rfl
      rw [e]
      simp only [u1, u2, Matrix.cons_val]
      norm_num
    · change (v : ℤ) * a 13 - (v : ℤ) * a 12 * u1 13 - (v : ℤ) * a 13 * u2 13 ≡ ((alpha (cs5.getD t []) (bOf a v) 13 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 13 = 0 := rfl
      rw [e]
      simp only [u1, u2, Matrix.cons_val]
      norm_num
    · change (v : ℤ) * a 14 - (v : ℤ) * a 12 * u1 14 - (v : ℤ) * a 13 * u2 14 ≡ ((alpha (cs5.getD t []) (bOf a v) 14 : ℕ) : ℤ) [ZMOD 5]
      have e : alpha (cs5.getD t []) (bOf a v) 14 = (bOf a v / 5 ^ 9) % 5 := rfl
      rw [e, hdig 9]
      exact hr 14
  refine ⟨t, ht, v, hv, ?_, hcong⟩
  unfold cert5 at hcert
  have hc1 := List.all_eq_true.mp hcert t (List.mem_range.mpr ht)
  have hc2 := List.all_eq_true.mp hc1 (bOf a v) (List.mem_range.mpr hb)
  rw [Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hc2
  rcases hc2 with hne | hmem
  · exfalso
    have hE' : Equi (sa (fun k => (v : ℤ) * a k)) (Pn n) := by
      have := equi_unit (sa a) (Pn n) v 0 (unit_v v hv) hE
      simp only [add_zero] at this
      convert this using 2
      simp [sa, mul_sum, mul_assoc]
    exact lev5_noequi n (rel_of_relOK n hrel) cs5 t (by rw [cs5_size]; exact ht) (cs5_len t ht) (bOf a v) hb
      (fun k => (v : ℤ) * a k) hcong (by rw [← tables5_dd]; exact hne) hE'
  · exact hmem

end L15
