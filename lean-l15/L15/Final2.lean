import Mathlib
import L15.Final
/-! # L15 from per-group certificates that compute their own level-25 zeros and check their exact counts

`cert25cnt` (one enumeration for the tables of a group of lines, their FFTs, then one enumeration for the counts)
replaces `cert25line` + `cntOK` of `L15_of_certs`: no list `Z25` to produce beforehand. -/
namespace L15
open Finset

/-- For the lines of a group: the zeros in `F_P` of their level-25 DFTs, and their candidates have non-uniform counts
mod 25. -/
def cert25cnt (n : ℕ) (Lg ddg : Array (List ℕ)) : Bool :=
  let T := tables25 n Lg ddg
  let Zs : List (ℕ × ℕ) := (List.range Lg.size).flatMap fun t =>
    (zerosOf (fft Qp wp5 12 (T.getD t #[]))).map fun b => (t, b)
  cntOK n (Zs.map (candOf Lg ddg)).toArray

theorem mem_zerosOf (F : Array ℕ) (b : ℕ) (hb : b < F.size) (h : F.getD b 0 = 0) : b ∈ zerosOf F := by
  simp only [zerosOf, List.mem_filter, List.mem_range, beq_iff_eq]
  exact ⟨hb, h⟩

theorem fft_size (Q : ℕ) (wp : Array ℕ) : ∀ D (H : Array ℕ), (fft Q wp D H).size = 5 ^ D := by
  intro D H
  induction D generalizing H with
  | zero => simp [fft]
  | succ D ih => simp [fft, comb, pow_succ, Nat.mul_comm]

/-- The counts of a candidate found by `cert25cnt` are not uniform mod 25. -/
theorem cert25cnt_spec (n : ℕ) (Lg ddg : Array (List ℕ)) (h : cert25cnt n Lg ddg = true) (t : ℕ) (ht : t < Lg.size)
    (b : ℕ) (hb : b < 5 ^ 12) (hz : (fft Qp wp5 12 ((tables25 n Lg ddg).getD t #[])).getD b 0 = 0) :
    ∃ y : ℕ, y < 25 ∧ ((Pn n).filter (fun l => sa (cvec (candOf Lg ddg (t, b))) l % 25 = (y : ℤ))).card ≠
      ((Pn n).filter (fun l => sa (cvec (candOf Lg ddg (t, b))) l % 25 = ((0 : ℕ) : ℤ))).card := by
  simp only [cert25cnt] at h
  set Zs : List (ℕ × ℕ) := (List.range Lg.size).flatMap fun t =>
    (zerosOf (fft Qp wp5 12 ((tables25 n Lg ddg).getD t #[]))).map fun b => (t, b)
  have hmem : (t, b) ∈ Zs := by
    simp only [Zs, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨t, ht, b, mem_zerosOf _ b (by rw [fft_size]; exact hb) hz, rfl⟩
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
  set cands := (Zs.map (candOf Lg ddg)).toArray
  have hjs : j < cands.size := by simp [cands, hj]
  have hcj : cands.getD j [] = candOf Lg ddg (t, b) := by simp [cands, Array.getD, hj, hje]
  have h1 := List.all_eq_true.mp h j (List.mem_range.mpr hjs)
  obtain ⟨y, hy, hne⟩ := List.any_eq_true.mp h1
  rw [List.mem_range] at hy
  rw [bne_iff_ne, ne_eq, counts25_entry n cands j hjs y hy, counts25_entry n cands j hjs 0 (by norm_num), hcj] at hne
  exact ⟨y, hy, fun hc => hne (by rw [hc])⟩

/-- **Level 5 to a line**: an equidistributed `a` is, up to a unit, `≡ L̄` mod 5 for a listed line. -/
theorem level5_line (n : ℕ) (Z : List (ℕ × ℕ)) (Ls : Array (List ℕ)) (hrel : relOK n = true)
    (h5 : cert5 n Z = true) (hcov : coverOK Z Ls = true) (a : Fin 15 → ℤ) (hE0 : Equi (sa a) (Pn n)) :
    ∃ i < Ls.size, ∃ c : ℕ, IsUnit ((c : ℤ) : ZMod 125) ∧
      ∀ k : Fin 15, (c : ℤ) * a k ≡ ((Ls.getD i []).getD k.val 0 : ℤ) [ZMOD 5] := by
  obtain ⟨t, ht, v, hv, hZ, hcong⟩ := lev5_final n hrel Z h5 a hE0
  set α0 := ((v : ℤ) * a 12 % 5).toNat
  set β0 := ((v : ℤ) * a 13 % 5).toNat
  have hα0 : (α0 : ℤ) = (v : ℤ) * a 12 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hβ0 : (β0 : ℤ) = (v : ℤ) * a 13 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hc25 : α0 + 5 * β0 < 25 := by omega
  -- the line through the level-5 zero
  have hc1 := List.all_eq_true.mp hcov _ hZ
  have hc2 := List.all_eq_true.mp hc1 (α0 + 5 * β0) (List.mem_range.mpr hc25)
  obtain ⟨i, hi, hc3⟩ := List.any_eq_true.mp hc2
  obtain ⟨μ, hμ, hc4⟩ := List.any_eq_true.mp hc3
  rw [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc4
  obtain ⟨hμ0, hc5⟩ := hc4
  rw [List.mem_range] at hi hμ
  have hcm : (α0 + 5 * β0) % 5 = α0 := by omega
  have hcd : (α0 + 5 * β0) / 5 = β0 := by omega
  set L := Ls.getD i []
  have hvL : ∀ k : Fin 15, (v : ℤ) * a k ≡ (μ : ℤ) * L.getD k.val 0 [ZMOD 5] := by
    intro k
    have h6 := List.all_eq_true.mp hc5 k (List.mem_finRange k)
    rw [beq_iff_eq, hcm, hcd] at h6
    have h7 : ((alpha (cs5.getD t []) (bOf a v) k + α0 * u1N.getD k.val 0 + β0 * u2N.getD k.val 0 : ℕ) : ℤ) ≡
        ((μ * L.getD k.val 0 : ℕ) : ℤ) [ZMOD 5] := by
      unfold Int.ModEq; exact_mod_cast congrArg (fun m : ℕ => (m : ℤ)) h6
    push_cast at h7
    have h8 := hcong k
    rw [u1_eq, u2_eq] at h8
    have ha12 : (α0 : ℤ) ≡ (v : ℤ) * a 12 [ZMOD 5] := by rw [hα0]; exact Int.mod_modEq _ _
    have hb13 : (β0 : ℤ) ≡ (v : ℤ) * a 13 [ZMOD 5] := by rw [hβ0]; exact Int.mod_modEq _ _
    have h10 : (v : ℤ) * a k ≡ alpha (cs5.getD t []) (bOf a v) k + α0 * u1N.getD k.val 0 + β0 * u2N.getD k.val 0
        [ZMOD 5] := by
      set A := (alpha (cs5.getD t []) (bOf a v) k : ℤ)
      set x1 := (u1N.getD k.val 0 : ℤ)
      set x2 := (u2N.getD k.val 0 : ℤ)
      calc (v : ℤ) * a k = ((v : ℤ) * a k - v * a 12 * x1 - v * a 13 * x2) + (v * a 12 * x1 + v * a 13 * x2) := by ring
        _ ≡ A + (v * a 12 * x1 + v * a 13 * x2) [ZMOD 5] := Int.ModEq.add_right _ h8
        _ ≡ A + (α0 * x1 + β0 * x2) [ZMOD 5] :=
          Int.ModEq.add_left _ (Int.ModEq.add (Int.ModEq.mul_right _ ha12.symm) (Int.ModEq.mul_right _ hb13.symm))
        _ = A + α0 * x1 + β0 * x2 := by ring
    exact h10.trans h7
  -- normalize to `a' ≡ L̄ (mod 5)`
  obtain ⟨hwmem, hw⟩ := inv5 μ hμ hμ0
  set w := μ ^ 3 % 5
  set a' : Fin 15 → ℤ := fun k => ((w * v : ℕ) : ℤ) * a k
  have ha' : ∀ k : Fin 15, a' k ≡ (L.getD k.val 0 : ℤ) [ZMOD 5] := by
    intro k
    have hw' : ((w : ℤ) * μ) ≡ 1 [ZMOD 5] := by
      unfold Int.ModEq; rw [mul_comm]; exact_mod_cast hw
    calc a' k = (w : ℤ) * ((v : ℤ) * a k) := by simp only [a']; push_cast; ring
      _ ≡ (w : ℤ) * ((μ : ℤ) * L.getD k.val 0) [ZMOD 5] := Int.ModEq.mul_left _ (hvL k)
      _ = ((w : ℤ) * μ) * L.getD k.val 0 := by ring
      _ ≡ 1 * L.getD k.val 0 [ZMOD 5] := Int.ModEq.mul_right _ hw'
      _ = L.getD k.val 0 := one_mul _
  have hunit : IsUnit (((w * v : ℕ) : ℤ) : ZMod 125) := by
    push_cast
    exact (by simpa using unit_v w hwmem : IsUnit ((w : ℤ) : ZMod 125)).mul (by simpa using unit_v v hv)
  have hE' : Equi (sa a') (Pn n) := by
    have := equi_unit (sa a) (Pn n) ((w * v : ℕ) : ℤ) 0 hunit hE0
    convert this using 1; funext l; rw [sa_smul]; ring
  refine ⟨i, hi, w * v, hunit, ha'⟩

/-- **Level 25 and counts on one line**: if `a' ≡ L̄` mod 5 is equidistributed, the DFT of the line vanishes at some
`b` whose candidate has uniform counts mod 25. -/
theorem line_zero_uniform (n : ℕ) (hrelP : ∀ l ∈ Pn n, sa u1 l ≡ 2 [ZMOD 5] ∧ sa u2 l ≡ 2 [ZMOD 5])
    (Lg ddg : Array (List ℕ)) (t : ℕ) (ht : t < Lg.size) (js : List ℕ) (M : List (List ℕ))
    (hok : lineOK (Lg.getD t []) js (ddg.getD t []) M = true) (a' : Fin 15 → ℤ)
    (ha' : ∀ k : Fin 15, a' k ≡ ((Lg.getD t []).getD k.val 0 : ℤ) [ZMOD 5]) (hE' : Equi (sa a') (Pn n)) :
    ∃ b < 5 ^ 12, (fft Qp wp5 12 ((tables25 n Lg ddg).getD t #[])).getD b 0 = 0 ∧ ∀ y : ℕ, y < 25 →
      ((Pn n).filter (fun l => sa (cvec (candOf Lg ddg (t, b))) l % 25 = (y : ℤ))).card =
      ((Pn n).filter (fun l => sa (cvec (candOf Lg ddg (t, b))) l % 25 = ((0 : ℕ) : ℤ))).card := by
  set L := Lg.getD t []
  set dd := ddg.getD t []
  have hz := lev25_zero n hrelP Lg ddg t ht js M hok a' ha' hE'
  set b := bL L js dd M a'
  refine ⟨b, bL_lt L js dd M hok a', hz, fun y hy => ?_⟩
  set τ := ((tab L js M a').1 : ℤ)
  set α := ((tab L js M a').2.1 : ℤ)
  set β := ((tab L js M a').2.2 : ℤ)
  have hE2 : Equi (fun l => (1 + 120 * τ) * sa a' l + (-10 * α - 10 * β)) (Pn n) :=
    equi_unit (sa a') (Pn n) (1 + 120 * τ) (-10 * α - 10 * β) (unit_galois τ) hE'
  have hg : ∀ l ∈ Pn n, sa (cvec (candOf Lg ddg (t, b))) l ≡ (1 + 120 * τ) * sa a' l + (-10 * α - 10 * β) [ZMOD 25] := by
    intro l hl
    have hnorm := lev25_norm L js dd M hok a' ha'
    have hck : ∀ k : Fin 15, cvec (candOf Lg ddg (t, b)) k ≡ (1 + 120 * τ) * a' k - 5 * α * u1 k - 5 * β * u2 k
        [ZMOD 25] := by
      intro k
      simp only [cvec, candOf_getD]
      push_cast
      exact ((Int.mod_modEq _ _).trans (hnorm k).symm)
    have hs1 : sa (cvec (candOf Lg ddg (t, b))) l ≡ ∑ k : Fin 15, ((1 + 120 * τ) * a' k - 5 * α * u1 k - 5 * β * u2 k) *
        (S l).getD k.val 0 [ZMOD 25] := by
      apply Int.ModEq.sum; intro k _; exact Int.ModEq.mul_right _ (hck k)
    have hs2 : ∑ k : Fin 15, ((1 + 120 * τ) * a' k - 5 * α * u1 k - 5 * β * u2 k) * (S l).getD k.val 0 =
        (1 + 120 * τ) * sa a' l - 5 * α * sa u1 l - 5 * β * sa u2 l := by
      simp only [sa, mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro k _; ring
    obtain ⟨hu1, hu2⟩ := hrelP l hl
    have k1 : 5 * α * sa u1 l ≡ 5 * α * 2 [ZMOD 25] := by
      have := Int.ModEq.mul_left' (c := 5) (Int.ModEq.mul_left α hu1)
      calc 5 * α * sa u1 l = 5 * (α * sa u1 l) := by ring
        _ ≡ 5 * (α * 2) [ZMOD 5 * 5] := this
        _ = 5 * α * 2 := by ring
    have k2 : 5 * β * sa u2 l ≡ 5 * β * 2 [ZMOD 25] := by
      have := Int.ModEq.mul_left' (c := 5) (Int.ModEq.mul_left β hu2)
      calc 5 * β * sa u2 l = 5 * (β * sa u2 l) := by ring
        _ ≡ 5 * (β * 2) [ZMOD 5 * 5] := this
        _ = 5 * β * 2 := by ring
    rw [hs2] at hs1
    refine hs1.trans ?_
    calc (1 + 120 * τ) * sa a' l - 5 * α * sa u1 l - 5 * β * sa u2 l
        ≡ (1 + 120 * τ) * sa a' l - 5 * α * 2 - 5 * β * 2 [ZMOD 25] := Int.ModEq.sub (Int.ModEq.sub_left _ k1) k2
      _ = (1 + 120 * τ) * sa a' l + (-10 * α - 10 * β) := by ring
  have ey := equi_mod25 _ _ (Pn n) hE2 hg y hy
  have e0 := equi_mod25 _ _ (Pn n) hE2 hg 0 (by norm_num)
  omega

theorem getD_extract'' (a : Array (List ℕ)) (s e t : ℕ) (h : s + t < e) (h' : s + t < a.size) :
    (a.extract s e).getD t [] = a.getD (s + t) [] := by
  have ht : t < (a.extract s e).size := by simp; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Array.getElem_extract,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h']

/-- **L15 at `n` from the certificates**, level 25 and counts by groups of `K` lines. -/
theorem L15_of_certs2 (n K : ℕ) (hK : 0 < K) (Z : List (ℕ × ℕ)) (Ls jss dds : Array (List ℕ))
    (Ms : Array (List (List ℕ))) (hsz : dds.size = Ls.size) (hrel : relOK n = true) (h5 : cert5 n Z = true)
    (hcov : coverOK Z Ls = true) (hlines : linesOK Ls jss dds Ms = true)
    (hg : ∀ g < (Ls.size + K - 1) / K, cert25cnt n (Ls.extract (g * K) (g * K + K)) (dds.extract (g * K) (g * K + K)) = true)
    (a : Fin 15 → ℤ) (k0 : ℤ) : ¬ Equi (fun l => sa a l + k0) (Pn n) := by
  intro hE
  have hE0 : Equi (sa a) (Pn n) := by
    have := equi_unit _ _ 1 (-k0) isUnit_one hE
    convert this using 1; funext l; ring
  obtain ⟨i, hi, c, hc, ha'⟩ := level5_line n Z Ls hrel h5 hcov a hE0
  have hE' : Equi (sa (fun k => (c : ℤ) * a k)) (Pn n) := by
    have := equi_unit (sa a) (Pn n) (c : ℤ) 0 hc hE0
    convert this using 1; funext l; simp [sa, mul_sum, mul_assoc]
  have hgi : i / K < (Ls.size + K - 1) / K := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hK]
    have := Nat.div_mul_le_self i K
    rw [add_mul, one_mul]; omega
  have hdec : i / K * K + i % K = i := by rw [mul_comm]; exact Nat.div_add_mod i K
  have hmod := Nat.mod_lt i hK
  set Lg := Ls.extract (i / K * K) (i / K * K + K)
  set ddg := dds.extract (i / K * K) (i / K * K + K)
  have hLg : Lg.getD (i % K) [] = Ls.getD i [] := by
    simp only [Lg]; rw [getD_extract'' Ls _ _ _ (by omega) (by omega), hdec]
  have hddg : ddg.getD (i % K) [] = dds.getD i [] := by
    simp only [ddg]; rw [getD_extract'' dds _ _ _ (by omega) (by omega), hdec]
  have htg : i % K < Lg.size := by simp [Lg]; omega
  have hok := List.all_eq_true.mp hlines i (List.mem_range.mpr hi)
  rw [← hLg, ← hddg] at hok
  obtain ⟨b, hb, hz, hu⟩ := line_zero_uniform n (rel_of_relOK n hrel) Lg ddg (i % K) htg (jss.getD i []) (Ms.getD i [])
    hok _ (by rw [hLg]; exact ha') hE'
  obtain ⟨y, hy, hne⟩ := cert25cnt_spec n Lg ddg (hg (i / K) hgi) (i % K) htg b hb hz
  exact hne (hu y hy)

end L15
