import Mathlib
import L15.Lev5
import L15Fast.Lev25
/-! # L15, level 25: the tables of `tables25` are level-25 character sums -/
namespace L15
open Finset

theorem tables25_eq (n : ℕ) (Ls dds : Array (List ℕ)) :
    tables25 n Ls dds = ((gen n n n).map S).foldl
      (stepT Qp Ls.size (fun v t => ix12 (dds.getD t []) v) (fun v t => wp25.getD (dotL25 (Ls.getD t []) v) 0))
      (Array.replicate Ls.size (Array.replicate (5 ^ 12) 0)) := by
  rw [tables25, foldGen_eq, List.foldl_map]
  congr 1
  funext acc l
  rw [fold_S]
  rfl

theorem lev25_entry (n : ℕ) (Ls dds : Array (List ℕ)) (t : ℕ) (ht : t < Ls.size)
    (hdd : (dds.getD t []).length = 12) (b : ℕ) (hb : b < 5 ^ 12) :
    (((fft Qp wp5 12 ((tables25 n Ls dds).getD t #[])).getD b 0 : ℕ) : ZMod Qp) =
      ((gen n n n).map (fun l => (wp25.getD (dotL25 (Ls.getD t []) (S l)) 0 : ZMod Qp) *
        (w5 : ZMod Qp) ^ dot 12 b (ix12 (dds.getD t []) (S l)))).sum := by
  rw [tables25_eq, fft_table_entry' Qp w5 Ls.size 12 wp5 (by decide) wp5_spec w5_pow5 _ _ ((gen n n n).map S) t
    (fun a _ => by have := ix12_lt (dds.getD t []) a; rwa [hdd] at this) ht b hb, List.map_map]
  rfl

theorem dot_ix12 (v : Array ℤ) : ∀ (dd : List ℕ) (b : ℕ),
    dot dd.length b (ix12 dd v) = ∑ i ∈ range dd.length, (b / 5 ^ i % 5) * r5 v (dd.getD i 0)
  | [], b => by simp [dot]
  | k :: dd, b => by
    rw [List.length_cons, sum_range_succ', dot]
    have h1 : ix12 (k :: dd) v % 5 = r5 v k := by
      simp only [ix12, List.foldr_cons]; have := r5_lt v k; omega
    have h2 : ix12 (k :: dd) v / 5 = ix12 dd v := by
      simp only [ix12, List.foldr_cons]; have := r5_lt v k; omega
    rw [h1, h2, dot_ix12 v dd (b / 5)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, Nat.div_one, pow_succ,
      ← Nat.div_div_eq_div_mul]
    ring_nf
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm (5 ^ i) 5]

/-- The digit vector of `b` placed on the coordinates `dd`. -/
def beta (dd : List ℕ) (b : ℕ) (k : Fin 15) : ℕ :=
  ∑ i ∈ range dd.length, if dd.getD i 0 = k.val then b / 5 ^ i % 5 else 0

theorem sum_beta (dd : List ℕ) (hdd : ∀ i < dd.length, dd.getD i 0 < 15) (b : ℕ) (x : ℕ → ℤ) :
    ∑ k : Fin 15, (beta dd b k : ℤ) * x k.val = ∑ i ∈ range dd.length, ((b / 5 ^ i % 5 : ℕ) : ℤ) * x (dd.getD i 0) := by
  simp only [beta]
  push_cast
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hlt := hdd i (mem_range.mp hi)
  rw [sum_eq_single ⟨dd.getD i 0, hlt⟩]
  · simp
  · intro k _ hk
    have : dd.getD i 0 ≠ k.val := fun h => hk (Fin.ext h.symm)
    rw [ite_eq_right_iff.mpr (fun h => absurd h this), zero_mul]
  · simp

/-- The level-25 character sum of `a`. -/
def T25 (n : ℕ) (a : Fin 15 → ℤ) : ZMod Qp := ∑ l ∈ Pn n, (g125 : ZMod Qp) ^ (((5 : ℤ) * sa a l) % 125).toNat

theorem sum_g_5 : (∑ r ∈ range 125, g125 ^ ((5 * r) % 125)) % Qp = 0 := by native_decide

theorem T25_zero (n : ℕ) (a : Fin 15 → ℤ) (hE : Equi (sa a) (Pn n)) : T25 n a = 0 := by
  have hz := eval_zero (sa a) (Pn n) g125 5 Qp sum_g_5 hE
  have := (ZMod.natCast_eq_zero_iff _ Qp).mpr (Nat.dvd_of_mod_eq_zero hz)
  push_cast at this; exact this

theorem wp25_spec : ∀ e < 25, wp25.getD e 0 = g125 ^ (5 * e) % Qp := by native_decide

theorem foldl_range_sum (f : ℕ → ℕ) : ∀ m c, (List.range m).foldl (fun a k => a + f k) c = c + ∑ k ∈ range m, f k
  | 0, c => by simp
  | m + 1, c => by rw [List.range_succ, List.foldl_append, foldl_range_sum f m c, sum_range_succ]; simp [add_assoc]

theorem r25_modEq (v : Array ℤ) (k : ℕ) : v.getD k 0 ≡ (r25 v k : ℤ) [ZMOD 25] := by
  simp only [r25]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  exact (Int.mod_modEq _ _).symm

/-- **Level 25**: entry `b` of the DFT of line `t` is the level-25 character sum of every `a ≡ L + 5·beta(b) (mod 25)`. -/
theorem lev25_sum (n : ℕ) (Ls dds : Array (List ℕ)) (t : ℕ) (ht : t < Ls.size)
    (hdd : (dds.getD t []).length = 12) (hdd' : ∀ i < 12, (dds.getD t []).getD i 0 < 15) (b : ℕ) (hb : b < 5 ^ 12)
    (a : Fin 15 → ℤ) (ha : ∀ k : Fin 15, a k ≡ ((Ls.getD t []).getD k.val 0 : ℤ) + 5 * beta (dds.getD t []) b k [ZMOD 25]) :
    (((fft Qp wp5 12 ((tables25 n Ls dds).getD t #[])).getD b 0 : ℕ) : ZMod Qp) = T25 n a := by
  rw [lev25_entry n Ls dds t ht hdd b hb, T25, Pn, List.sum_toFinset _ (nodup_gen n n n)]
  congr 1
  apply List.map_congr_left
  intro l _
  set L := Ls.getD t []
  set dd := dds.getD t []
  have hdl : dotL25 L (S l) < 25 := by simp only [dotL25]; omega
  rw [wp25_spec _ hdl, ZMod.natCast_mod, w5_cast]
  push_cast
  rw [← pow_mul, ← pow_add]
  symm
  apply pow_g_emod
  -- `5 sa a ≡ 5 (L·S mod 25) + 25 Σ_i b_i S_{dd i}`
  have h1 : sa a l ≡ ∑ k : Fin 15, ((L.getD k.val 0 : ℤ) + 5 * beta dd b k) * (S l).getD k.val 0 [ZMOD 25] := by
    apply Int.ModEq.sum; intro k _; exact Int.ModEq.mul_right _ (ha k)
  have h2 : ∑ k : Fin 15, ((L.getD k.val 0 : ℤ) + 5 * beta dd b k) * (S l).getD k.val 0 =
      ∑ k : Fin 15, (L.getD k.val 0 : ℤ) * (S l).getD k.val 0 +
        5 * ∑ k : Fin 15, (beta dd b k : ℤ) * (S l).getD k.val 0 := by
    rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro k _; ring
  have h3 : ∑ k : Fin 15, (L.getD k.val 0 : ℤ) * (S l).getD k.val 0 ≡ (dotL25 L (S l) : ℤ) [ZMOD 25] := by
    simp only [dotL25, foldl_range_sum, zero_add]
    push_cast
    refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
    rw [← Fin.sum_univ_eq_sum_range (fun k => (L.getD k 0 : ℤ) * (r25 (S l) k : ℤ)) 15]
    apply Int.ModEq.sum; intro k _; exact Int.ModEq.mul_left _ (r25_modEq _ _)
  have h4 : ∑ k : Fin 15, (beta dd b k : ℤ) * (S l).getD k.val 0 ≡
      (dot 12 b (ix12 dd (S l)) : ℤ) [ZMOD 5] := by
    rw [sum_beta dd (by rw [hdd]; exact hdd') b (fun k => (S l).getD k 0)]
    have := dot_ix12 (S l) dd b
    rw [hdd] at this ⊢
    rw [this]; push_cast
    apply Int.ModEq.sum; intro i _; exact Int.ModEq.mul_left _ (r5_modEq _ _)
  have h5 := Int.ModEq.mul_left' (c := 5) (h1.trans (h2 ▸ Int.ModEq.add h3 (Int.ModEq.mul_left' (c := 5) h4)))
  push_cast
  calc (5 : ℤ) * sa a l ≡ 5 * ((dotL25 L (S l) : ℤ) + 5 * (dot 12 b (ix12 dd (S l)) : ℤ)) [ZMOD 5 * 25] := by
        simpa using h5
    _ = 5 * (dotL25 L (S l) : ℤ) + 25 * (dot 12 b (ix12 dd (S l)) : ℤ) := by ring

theorem u1_eq (k : Fin 15) : u1 k = (u1N.getD k.val 0 : ℤ) := by fin_cases k <;> rfl
theorem u2_eq (k : Fin 15) : u2 k = (u2N.getD k.val 0 : ℤ) := by fin_cases k <;> rfl

/-- Extension of `a` to `ℕ` (zero outside `0..14`). -/
def ext (a : Fin 15 → ℤ) (j : ℕ) : ℤ := if h : j < 15 then a ⟨j, h⟩ else 0

/-- `a = L + 5 c`. -/
def cOf (L : List ℕ) (a : Fin 15 → ℤ) (j : ℕ) : ℤ := (ext a j - L.getD j 0) / 5

def xOf (L js : List ℕ) (a : Fin 15 → ℤ) : List ℕ := [0, 1, 2].map (fun i => (cOf L a (js.getD i 0) % 5).toNat)

def tab (L js : List ℕ) (M : List (List ℕ)) (a : Fin 15 → ℤ) : ℕ × ℕ × ℕ := solve3 M (xOf L js a)

/-- `c'' = c − τ L − α u₁ − β u₂`. -/
def cpp (L js : List ℕ) (M : List (List ℕ)) (a : Fin 15 → ℤ) (j : ℕ) : ℤ :=
  cOf L a j - (tab L js M a).1 * L.getD j 0 - (tab L js M a).2.1 * u1N.getD j 0 - (tab L js M a).2.2 * u2N.getD j 0

/-- The level-25 DFT index of `a` on the line `(L, js, dd, M)`. -/
def bL (L js dd : List ℕ) (M : List (List ℕ)) (a : Fin 15 → ℤ) : ℕ :=
  digitsVal (dd.map (fun j => (cpp L js M a j % 5).toNat))

theorem getD_mem' (l : List ℕ) (i : ℕ) (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem lineOK_facts (L js dd : List ℕ) (M : List (List ℕ)) (h : lineOK L js dd M = true) :
    L.length = 15 ∧ js.length = 3 ∧ dd.length = 12 ∧ (∀ i < 12, dd.getD i 0 < 15) ∧ (∀ i < 3, js.getD i 0 < 15) ∧
    dd.Nodup ∧ (∀ k < 15, (k ∈ js ↔ k ∉ dd)) ∧
    (∀ x0 < 5, ∀ x1 < 5, ∀ x2 < 5, ∀ i < 3,
      ((solve3 M [x0, x1, x2]).1 * L.getD (js.getD i 0) 0 + (solve3 M [x0, x1, x2]).2.1 * u1N.getD (js.getD i 0) 0 +
        (solve3 M [x0, x1, x2]).2.2 * u2N.getD (js.getD i 0) 0) % 5 = [x0, x1, x2].getD i 0) := by
  simp only [lineOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hL, -⟩, hj⟩, hd⟩, hdd⟩, hjs⟩, hnd⟩, hpart⟩, hsol⟩ := h
  refine ⟨hL, hj, hd, fun i hi => hdd _ (getD_mem' _ _ (by omega)), fun i hi => hjs _ (getD_mem' _ _ (by omega)),
    hnd, fun k hk => ?_, fun x0 h0 x1 h1 x2 h2 i hi => ?_⟩
  · have := hpart k hk
    by_cases h1 : k ∈ js <;> by_cases h2 : k ∈ dd <;> simp_all
  · have := hsol (x0 + 5 * x1 + 25 * x2) (by omega) i hi
    have e : [(x0 + 5 * x1 + 25 * x2) % 5, (x0 + 5 * x1 + 25 * x2) / 5 % 5, (x0 + 5 * x1 + 25 * x2) / 25] =
        [x0, x1, x2] := by simp only [List.cons.injEq, and_true]; omega
    simp only [e] at this
    exact this

theorem xOf_len (L js : List ℕ) (a : Fin 15 → ℤ) : xOf L js a = [(cOf L a (js.getD 0 0) % 5).toNat,
    (cOf L a (js.getD 1 0) % 5).toNat, (cOf L a (js.getD 2 0) % 5).toNat] := rfl

theorem cpp_beta (L js dd : List ℕ) (M : List (List ℕ)) (hok : lineOK L js dd M = true) (a : Fin 15 → ℤ)
    (k : Fin 15) : cpp L js M a k.val ≡ (beta dd (bL L js dd M a) k : ℤ) [ZMOD 5] := by
  obtain ⟨hL, hj, hd, hdd, hjs, hnd, hpart, hsol⟩ := lineOK_facts L js dd M hok
  have hdig : ∀ i, (bL L js dd M a / 5 ^ i) % 5 = (dd.map (fun j => (cpp L js M a j % 5).toNat)).getD i 0 :=
    digitsVal_digit _ (by intro d hd; simp only [List.mem_map] at hd; obtain ⟨j, -, rfl⟩ := hd; omega)
  by_cases hk : k.val ∈ dd
  · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hk
    have hgi : dd.getD i 0 = k.val := by rw [List.getD_eq_getElem _ _ hi, hie]
    have hb : beta dd (bL L js dd M a) k = bL L js dd M a / 5 ^ i % 5 := by
      rw [beta, sum_eq_single i]
      · rw [if_pos hgi]
      · intro i' hi' hne
        rw [if_neg]
        intro h'
        apply hne
        have hi'l : i' < dd.length := mem_range.mp hi'
        rw [List.getD_eq_getElem _ _ hi'l] at h'
        exact (List.Nodup.getElem_inj_iff hnd).mp (h'.trans hie.symm)
      · intro h'; exact absurd (mem_range.mpr hi) h'
    rw [hb, hdig i, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map, hie]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    exact (Int.mod_modEq _ _).symm
  · have hkj : k.val ∈ js := (hpart k.val k.isLt).mpr hk
    have hb : beta dd (bL L js dd M a) k = 0 := by
      rw [beta]
      apply sum_eq_zero
      intro i hi
      rw [if_neg]
      intro h'
      exact hk (h' ▸ getD_mem' dd i (mem_range.mp hi))
    rw [hb]
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hkj
    rw [hj] at hi
    have hgi : js.getD i 0 = k.val := by rw [List.getD_eq_getElem _ _ (by omega), hie]
    have hx : ∀ i' < 3, (xOf L js a).getD i' 0 < 5 := by
      intro i' hi'; rw [xOf_len]; interval_cases i' <;> simp <;> omega
    have hs := hsol ((xOf L js a).getD 0 0) (hx 0 (by norm_num)) ((xOf L js a).getD 1 0) (hx 1 (by norm_num))
      ((xOf L js a).getD 2 0) (hx 2 (by norm_num)) i hi
    have hx3 : [(xOf L js a).getD 0 0, (xOf L js a).getD 1 0, (xOf L js a).getD 2 0] = xOf L js a := by
      rw [xOf_len]; rfl
    rw [hx3, hgi] at hs
    have hxi : ((xOf L js a).getD i 0 : ℤ) ≡ cOf L a k.val [ZMOD 5] := by
      rw [xOf_len]
      interval_cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
        (rw [← hgi, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]; exact Int.mod_modEq _ _)
    simp only [cpp, tab]
    have h5 : ((((solve3 M (xOf L js a)).1 * L.getD k.val 0 + (solve3 M (xOf L js a)).2.1 * u1N.getD k.val 0 +
        (solve3 M (xOf L js a)).2.2 * u2N.getD k.val 0 : ℕ)) : ℤ) ≡ ((xOf L js a).getD i 0 : ℤ) [ZMOD 5] := by
      rw [← hs]; push_cast; exact (Int.mod_modEq _ _).symm
    push_cast at h5
    have := (hxi.symm.trans h5.symm)
    unfold Int.ModEq at this ⊢
    omega

/-- **Normalization at level 25.** If `a ≡ L̄ (mod 5)`, then with `(τ, α, β)` from `M`,
`(1 + 120τ)·a − 5α u₁ − 5β u₂ ≡ L + 5·beta(dd, b) (mod 25)` for `b = bL …` (Galois and relations). -/
theorem lev25_norm (L js dd : List ℕ) (M : List (List ℕ)) (hok : lineOK L js dd M = true) (a : Fin 15 → ℤ)
    (ha : ∀ k : Fin 15, a k ≡ (L.getD k.val 0 : ℤ) [ZMOD 5]) (k : Fin 15) :
    (1 + 120 * ((tab L js M a).1 : ℤ)) * a k - 5 * ((tab L js M a).2.1 : ℤ) * u1 k -
      5 * ((tab L js M a).2.2 : ℤ) * u2 k ≡
      (L.getD k.val 0 : ℤ) + 5 * beta dd (bL L js dd M a) k [ZMOD 25] := by
  have hc := cpp_beta L js dd M hok a k
  have hdv : (5 : ℤ) ∣ a k - L.getD k.val 0 := (ha k).symm.dvd
  have hext : ext a k.val = a k := by simp [ext, k.isLt]
  have hak : a k = L.getD k.val 0 + 5 * cOf L a k.val := by
    rw [cOf, hext, Int.mul_ediv_cancel' hdv]; ring
  have h5 := Int.ModEq.mul_left' (c := 5) hc
  rw [u1_eq, u2_eq]
  simp only [cpp] at h5
  rw [hak]
  set c := cOf L a k.val
  set τ := ((tab L js M a).1 : ℤ)
  set α := ((tab L js M a).2.1 : ℤ)
  set β := ((tab L js M a).2.2 : ℤ)
  have e : (1 + 120 * τ) * (L.getD k.val 0 + 5 * c) - 5 * α * (u1N.getD k.val 0 : ℤ) - 5 * β * (u2N.getD k.val 0 : ℤ) =
      L.getD k.val 0 + 5 * (c - τ * L.getD k.val 0 - α * u1N.getD k.val 0 - β * u2N.getD k.val 0) +
        25 * (5 * τ * L.getD k.val 0 + 24 * τ * c) := by ring
  rw [e]
  have h25 : (25 : ℤ) * (5 * τ * L.getD k.val 0 + 24 * τ * c) ≡ 0 [ZMOD 25] := by
    unfold Int.ModEq; simp
  calc _ ≡ (L.getD k.val 0 : ℤ) + 5 * (c - τ * L.getD k.val 0 - α * u1N.getD k.val 0 - β * u2N.getD k.val 0) + 0
        [ZMOD 25] := Int.ModEq.add_left _ h25
    _ = (L.getD k.val 0 : ℤ) + 5 * (c - τ * L.getD k.val 0 - α * u1N.getD k.val 0 - β * u2N.getD k.val 0) := by ring
    _ ≡ _ [ZMOD 25] := by
      apply Int.ModEq.add_left
      push_cast at h5
      simpa [τ, α, β, c] using h5

/-- **Relation shift at level 25.** -/
theorem T25_rel (n : ℕ) (hrel : ∀ l ∈ Pn n, sa u1 l ≡ 2 [ZMOD 5] ∧ sa u2 l ≡ 2 [ZMOD 5]) (a : Fin 15 → ℤ) (α β : ℤ) :
    T25 n a = (g125 : ZMod Qp) ^ ((50 * (α + β)) % 125).toNat *
      T25 n (fun k => a k - 5 * α * u1 k - 5 * β * u2 k) := by
  rw [T25, T25, mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [← pow_add]
  apply pow_g_emod
  have hs : sa a l = sa (fun k => a k - 5 * α * u1 k - 5 * β * u2 k) l + 5 * α * sa u1 l + 5 * β * sa u2 l := by
    simp only [sa, mul_sum]; rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro k _; ring
  obtain ⟨h1, h2⟩ := hrel l hl
  have e1 : (((5 : ℤ) * sa (fun k => a k - 5 * α * u1 k - 5 * β * u2 k) l) % 125).toNat =
      (((5 : ℤ) * sa (fun k => a k - 5 * α * u1 k - 5 * β * u2 k) l) % 125 : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  have e2 : (((50 : ℤ) * (α + β)) % 125).toNat = (((50 : ℤ) * (α + β)) % 125 : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  push_cast
  rw [e1, e2, hs]
  have k1 : 25 * (α * sa u1 l) ≡ 25 * (α * 2) [ZMOD 125] :=
    Int.ModEq.mul_left' (c := 25) (Int.ModEq.mul_left _ h1)
  have k2 : 25 * (β * sa u2 l) ≡ 25 * (β * 2) [ZMOD 125] :=
    Int.ModEq.mul_left' (c := 25) (Int.ModEq.mul_left _ h2)
  have := Int.ModEq.add (Int.ModEq.add
    (Int.mod_modEq (5 * sa (fun k => a k - 5 * α * u1 k - 5 * β * u2 k) l) 125).symm k1) k2
  calc 5 * (sa (fun k => a k - 5 * α * u1 k - 5 * β * u2 k) l + 5 * α * sa u1 l + 5 * β * sa u2 l)
      = 5 * sa (fun k => a k - 5 * α * u1 k - 5 * β * u2 k) l + 25 * (α * sa u1 l) + 25 * (β * sa u2 l) := by ring
    _ ≡ 5 * sa (fun k => a k - 5 * α * u1 k - 5 * β * u2 k) l % 125 + 25 * (α * 2) + 25 * (β * 2) [ZMOD 125] := this
    _ ≡ _ [ZMOD 125] := by unfold Int.ModEq; omega

theorem unit_galois (τ : ℤ) : IsUnit (((1 + 120 * τ : ℤ)) : ZMod 125) := by
  refine IsUnit.of_mul_eq_one (((1 + 5 * τ + 25 * τ ^ 2 : ℤ)) : ZMod 125) ?_
  have h : ((1 + 120 * τ) * (1 + 5 * τ + 25 * τ ^ 2) : ℤ) = 1 + 125 * (τ + 5 * τ ^ 2 + 24 * τ ^ 3) := by ring
  push_cast
  rw [show ((1 : ZMod 125) + 120 * τ) * (1 + 5 * τ + 25 * τ ^ 2) =
    (((1 + 120 * τ) * (1 + 5 * τ + 25 * τ ^ 2) : ℤ) : ZMod 125) by push_cast; ring, h]
  push_cast
  rw [show (125 : ZMod 125) = 0 by decide]
  ring

theorem entry25_zero (n : ℕ) (Ls dds : Array (List ℕ)) (t b : ℕ) (hb : b < 5 ^ 12)
    (h0 : (((fft Qp wp5 12 ((tables25 n Ls dds).getD t #[])).getD b 0 : ℕ) : ZMod Qp) = 0) :
    (fft Qp wp5 12 ((tables25 n Ls dds).getD t #[])).getD b 0 = 0 := by
  have hlt : (fft Qp wp5 12 ((tables25 n Ls dds).getD t #[])).getD b 0 < Qp := by
    rw [fft_spec Qp w5 wp5 wp5_spec w5_pow5 12 _ b hb]
    exact Nat.mod_lt _ (by decide)
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact Nat.eq_zero_of_dvd_of_lt h0 hlt

theorem bL_lt (L js dd : List ℕ) (M : List (List ℕ)) (hok : lineOK L js dd M = true) (a : Fin 15 → ℤ) :
    bL L js dd M a < 5 ^ 12 := by
  obtain ⟨-, -, hd, -⟩ := lineOK_facts L js dd M hok
  have := digitsVal_lt (dd.map (fun j => (cpp L js M a j % 5).toNat))
    (by intro d hd; simp only [List.mem_map] at hd; obtain ⟨j, -, rfl⟩ := hd; omega)
  rwa [List.length_map, hd] at this

/-- **Level 25**: if `a ≡ L̄ (mod 5)` and `a · S` is equidistributed mod 125, the DFT of line `t` vanishes at `bL`. -/
theorem lev25_zero (n : ℕ) (hrel : ∀ l ∈ Pn n, sa u1 l ≡ 2 [ZMOD 5] ∧ sa u2 l ≡ 2 [ZMOD 5])
    (Ls dds : Array (List ℕ)) (t : ℕ) (ht : t < Ls.size) (js : List ℕ) (M : List (List ℕ))
    (hok : lineOK (Ls.getD t []) js (dds.getD t []) M = true) (a : Fin 15 → ℤ)
    (ha : ∀ k : Fin 15, a k ≡ ((Ls.getD t []).getD k.val 0 : ℤ) [ZMOD 5]) (hE : Equi (sa a) (Pn n)) :
    (fft Qp wp5 12 ((tables25 n Ls dds).getD t #[])).getD (bL (Ls.getD t []) js (dds.getD t []) M a) 0 = 0 := by
  set L := Ls.getD t []
  set dd := dds.getD t []
  obtain ⟨-, -, hd, hdd, -⟩ := lineOK_facts L js dd M hok
  set τ := ((tab L js M a).1 : ℤ)
  set α := ((tab L js M a).2.1 : ℤ)
  set β := ((tab L js M a).2.2 : ℤ)
  have hE2 : Equi (sa (fun k => (1 + 120 * τ) * a k)) (Pn n) := by
    have := equi_unit (sa a) (Pn n) (1 + 120 * τ) 0 (unit_galois τ) hE
    simp only [add_zero] at this
    convert this using 2
    simp [sa, mul_sum, mul_assoc]
  have h0 := T25_zero n _ hE2
  rw [T25_rel n hrel _ α β] at h0
  have h3 := g_pow_cancel _ _ h0
  apply entry25_zero n Ls dds t _ (bL_lt L js dd M hok a)
  rw [lev25_sum n Ls dds t ht hd hdd _ (bL_lt L js dd M hok a) _ (lev25_norm L js dd M hok a ha)]
  exact h3

end L15
