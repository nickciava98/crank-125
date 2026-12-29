import Mathlib
import L15.Count
/-! # L15 from the certificates: level 5, the lines, level 25, exact counts mod 25 -/
namespace L15
open Finset

/-- Every level-5 zero, shifted by the relations, is a multiple `μ L̄` of a listed line. -/
def coverOK (Z : List (ℕ × ℕ)) (Ls : Array (List ℕ)) : Bool :=
  Z.all fun tb => (List.range 25).all fun c =>
    (List.range Ls.size).any fun i => (List.range 5).any fun μ => μ != 0 &&
      (List.finRange 15).all fun k =>
        (alpha (cs5.getD tb.1 []) tb.2 k + c % 5 * u1N.getD k.val 0 + c / 5 * u2N.getD k.val 0) % 5 ==
          μ * (Ls.getD i []).getD k.val 0 % 5

def linesOK (Ls jss dds : Array (List ℕ)) (Ms : Array (List (List ℕ))) : Bool :=
  (List.range Ls.size).all fun i => lineOK (Ls.getD i []) (jss.getD i []) (dds.getD i []) (Ms.getD i [])

/-- Every entry of the level-25 DFT of the line `i` (data `L`, `dd`) is non-zero in `F_P`, or listed in `Z25`.
One table per check, so that the lines can be certified separately. -/
def cert25line (n : ℕ) (L dd : List ℕ) (i : ℕ) (Z25 : List (ℕ × ℕ)) : Bool :=
  let F := fft Qp wp5 12 ((tables25 n #[L] #[dd]).getD 0 #[])
  (List.range (5 ^ 12)).all fun b => F.getD b 0 != 0 || Z25.contains (i, b)

/-- The residue mod 25 of the normalized vector of a level-25 zero. -/
def candOf (Ls dds : Array (List ℕ)) (ib : ℕ × ℕ) : List ℕ :=
  (List.finRange 15).map fun k => ((Ls.getD ib.1 []).getD k.val 0 + 5 * beta (dds.getD ib.1 []) ib.2 k) % 25

theorem candOf_getD (Ls dds : Array (List ℕ)) (ib : ℕ × ℕ) (k : Fin 15) :
    (candOf Ls dds ib).getD k.val 0 = ((Ls.getD ib.1 []).getD k.val 0 + 5 * beta (dds.getD ib.1 []) ib.2 k) % 25 := by
  rw [candOf, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

theorem inv5 : ∀ μ < 5, μ ≠ 0 → μ ^ 3 % 5 ∈ [1, 2, 3, 4] ∧ μ * (μ ^ 3 % 5) % 5 = 1 := by decide

theorem sa_smul (c : ℤ) (a : Fin 15 → ℤ) (l : List ℕ) : sa (fun k => c * a k) l = c * sa a l := by
  simp only [sa, mul_sum, mul_assoc]

/-- **L15 at `n` from the certificates.** -/
theorem L15_of_certs (n : ℕ) (Z : List (ℕ × ℕ)) (Ls jss dds : Array (List ℕ)) (Ms : Array (List (List ℕ)))
    (Z25 : List (ℕ × ℕ)) (hrel : relOK n = true) (h5 : cert5 n Z = true) (hcov : coverOK Z Ls = true)
    (hlines : linesOK Ls jss dds Ms = true)
    (h25 : ∀ i < Ls.size, cert25line n (Ls.getD i []) (dds.getD i []) i Z25 = true)
    (hcnt : cntOK n (Z25.map (candOf Ls dds)).toArray = true) (a : Fin 15 → ℤ) (k0 : ℤ) :
    ¬ Equi (fun l => sa a l + k0) (Pn n) := by
  intro hE
  have hE0 : Equi (sa a) (Pn n) := by
    have := equi_unit _ _ 1 (-k0) isUnit_one hE
    convert this using 1; funext l; ring
  have hrelP := rel_of_relOK n hrel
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
  -- level 25 on the line `i`
  have hok := List.all_eq_true.mp hlines i (List.mem_range.mpr hi)
  set js := jss.getD i []
  set dd := dds.getD i []
  set M := Ms.getD i []
  have hz := lev25_zero n hrelP #[L] #[dd] 0 (by simp) js M hok a' ha' hE'
  set b := bL L js dd M a'
  have hb := bL_lt L js dd M hok a'
  have hZ25 : (i, b) ∈ Z25 := by
    have h2 := List.all_eq_true.mp (h25 i hi) b (List.mem_range.mpr hb)
    rw [Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at h2
    exact h2.resolve_left (fun h => h hz)
  -- exact counts mod 25
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hZ25
  set cands := (Z25.map (candOf Ls dds)).toArray
  have hjs : j < cands.size := by simp [cands, hj]
  have hcj : cands.getD j [] = candOf Ls dds (i, b) := by
    simp [cands, Array.getD, hj, hje]
  have h1 := List.all_eq_true.mp hcnt j (List.mem_range.mpr hjs)
  obtain ⟨y, hy, hne⟩ := List.any_eq_true.mp h1
  rw [List.mem_range] at hy
  rw [bne_iff_ne, ne_eq, counts25_entry n cands j hjs y hy, counts25_entry n cands j hjs 0 (by norm_num), hcj] at hne
  apply hne
  set τ := ((tab L js M a').1 : ℤ)
  set α := ((tab L js M a').2.1 : ℤ)
  set β := ((tab L js M a').2.2 : ℤ)
  have hE2 : Equi (fun l => (1 + 120 * τ) * sa a' l + (-10 * α - 10 * β)) (Pn n) :=
    equi_unit (sa a') (Pn n) (1 + 120 * τ) (-10 * α - 10 * β) (unit_galois τ) hE'
  have hg : ∀ l ∈ Pn n, sa (cvec (candOf Ls dds (i, b))) l ≡ (1 + 120 * τ) * sa a' l + (-10 * α - 10 * β) [ZMOD 25] := by
    intro l hl
    have hnorm := lev25_norm L js dd M hok a' ha'
    have hck : ∀ k : Fin 15, cvec (candOf Ls dds (i, b)) k ≡ (1 + 120 * τ) * a' k - 5 * α * u1 k - 5 * β * u2 k
        [ZMOD 25] := by
      intro k
      simp only [cvec, candOf_getD]
      push_cast
      exact ((Int.mod_modEq _ _).trans (hnorm k).symm)
    have hs1 : sa (cvec (candOf Ls dds (i, b))) l ≡ ∑ k : Fin 15, ((1 + 120 * τ) * a' k - 5 * α * u1 k - 5 * β * u2 k) *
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
  rw [show ((((Pn n).filter (fun l => sa (cvec (candOf Ls dds (i, b))) l % 25 = (y : ℤ))).card) =
    (((Pn n).filter (fun l => sa (cvec (candOf Ls dds (i, b))) l % 25 = ((0 : ℕ) : ℤ))).card)) by omega]

end L15
