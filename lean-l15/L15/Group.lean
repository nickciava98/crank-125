import Mathlib
import L15.Final
/-! # Level-25 certificates by groups of lines: one enumeration of the partitions for several tables -/
namespace L15

/-- Every entry of the level-25 DFT of every line of the group (global index `i0 + t`) is non-zero, or listed. -/
def cert25grp (n : ℕ) (Lg ddg : Array (List ℕ)) (i0 : ℕ) (Z25 : List (ℕ × ℕ)) : Bool :=
  let T := tables25 n Lg ddg
  (List.range Lg.size).all fun t =>
    let F := fft Qp wp5 12 (T.getD t #[])
    (List.range (5 ^ 12)).all fun b => F.getD b 0 != 0 || Z25.contains (i0 + t, b)

theorem fft_lt (H : Array ℕ) (b : ℕ) (hb : b < 5 ^ 12) : (fft Qp wp5 12 H).getD b 0 < Qp := by
  rw [fft_spec Qp w5 wp5 wp5_spec w5_pow5 12 H b hb]
  exact Nat.mod_lt _ (by decide)

theorem fft_entry_eq (n : ℕ) (Lg ddg : Array (List ℕ)) (t : ℕ) (ht : t < Lg.size) (hdd : (ddg.getD t []).length = 12)
    (b : ℕ) (hb : b < 5 ^ 12) :
    (fft Qp wp5 12 ((tables25 n #[Lg.getD t []] #[ddg.getD t []]).getD 0 #[])).getD b 0 =
      (fft Qp wp5 12 ((tables25 n Lg ddg).getD t #[])).getD b 0 := by
  have h1 := lev25_entry n #[Lg.getD t []] #[ddg.getD t []] 0 (by simp) (by simpa using hdd) b hb
  have h2 := lev25_entry n Lg ddg t ht hdd b hb
  have h3 : (((fft Qp wp5 12 ((tables25 n #[Lg.getD t []] #[ddg.getD t []]).getD 0 #[])).getD b 0 : ℕ) : ZMod Qp) =
      (((fft Qp wp5 12 ((tables25 n Lg ddg).getD t #[])).getD b 0 : ℕ) : ZMod Qp) := by
    rw [h1, h2]; rfl
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (fft_lt _ b hb), Nat.mod_eq_of_lt (fft_lt _ b hb)] at h3
  exact h3

theorem cert25line_of_grp (n : ℕ) (Lg ddg : Array (List ℕ)) (i0 : ℕ) (Z25 : List (ℕ × ℕ))
    (h : cert25grp n Lg ddg i0 Z25 = true) (t : ℕ) (ht : t < Lg.size) (hdd : (ddg.getD t []).length = 12) :
    cert25line n (Lg.getD t []) (ddg.getD t []) (i0 + t) Z25 = true := by
  have h1 := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simp only [cert25line]
  apply List.all_eq_true.mpr
  intro b hb
  rw [fft_entry_eq n Lg ddg t ht hdd b (List.mem_range.mp hb)]
  exact List.all_eq_true.mp h1 b hb

theorem getD_extract' (a : Array (List ℕ)) (s e t : ℕ) (h : s + t < e) (h' : s + t < a.size) :
    (a.extract s e).getD t [] = a.getD (s + t) [] := by
  have ht : t < (a.extract s e).size := by simp; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Array.getElem_extract,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h']

/-- The per-line certificates from certificates by groups of `K` lines. -/
theorem h25_of_groups (n K : ℕ) (hK : 0 < K) (Ls jss dds : Array (List ℕ)) (Ms : Array (List (List ℕ)))
    (Z25 : List (ℕ × ℕ)) (hsz : dds.size = Ls.size) (hlines : linesOK Ls jss dds Ms = true)
    (hg : ∀ g < (Ls.size + K - 1) / K,
      cert25grp n (Ls.extract (g * K) (g * K + K)) (dds.extract (g * K) (g * K + K)) (g * K) Z25 = true) :
    ∀ i < Ls.size, cert25line n (Ls.getD i []) (dds.getD i []) i Z25 = true := by
  intro i hi
  have hgi : i / K < (Ls.size + K - 1) / K := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hK]
    have := Nat.div_mul_le_self i K
    rw [add_mul, one_mul]; omega
  have hdec : i / K * K + i % K = i := by rw [mul_comm]; exact Nat.div_add_mod i K
  have hmod := Nat.mod_lt i hK
  have h1 := cert25line_of_grp n _ _ _ Z25 (hg (i / K) hgi) (i % K) (by simp; omega) (by
    rw [getD_extract' dds _ _ _ (by omega) (by omega), hdec]
    obtain ⟨-, -, hd, -⟩ := lineOK_facts _ _ _ _ (List.all_eq_true.mp hlines i (List.mem_range.mpr hi))
    exact hd)
  rw [getD_extract' Ls _ _ _ (by omega) (by omega), getD_extract' dds _ _ _ (by omega) (by omega), hdec] at h1
  exact h1

end L15
