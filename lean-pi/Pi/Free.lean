import Mathlib
/-! # Lemma `lem:free` of the article: the free action `σ₁` on 5-tuples of partitions

A 5-tuple of partitions is given by the multiplicity vectors `T n : ZMod 5 → ℕ` of its part sizes `n`; the set of
part sizes is a fixed finset `S` (`σ₁` does not change it). `|T_i| = Σ_n n·T n i`, `|T| = Σ_i |T_i|`,
`wsum T = Σ_i i·|T_i| (mod 5)`. `σ₁` shifts the vector of the smallest size, `(v₀,…,v₄) ↦ (v₄,v₀,…,v₃)`, then rotates
the components `T_i ↦ T_{i+c}` with the unique `c` that makes `wsum = 0`. On the set `X S` of the lemma (no part size
in all five components, at least two sizes, `5 ∤ |T|`, `wsum T = 0`) we prove: `σ₁` maps `X S` to itself
(`sigma_mem`), preserves `|T|` and the sizes, `σ₁⁵ = id` (`sigma_pow_five`) and `σ₁^r` has no fixed point for
`r = 1, …, 4` (`sigma_pow_ne`). -/
namespace Free

open Finset

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

abbrev Vec := ZMod 5 → ℕ
abbrev Tup := ℕ → Vec

def rot (c : ZMod 5) (v : Vec) : Vec := fun i => v (i + c)
def rho (c : ZMod 5) (T : Tup) : Tup := fun n => rot c (T n)
def tau (s : ℕ) (T : Tup) : Tup := fun n => if n = s then rot (-1) (T n) else T n

def comp (S : Finset ℕ) (T : Tup) (i : ZMod 5) : ℕ := ∑ n ∈ S, n * T n i
def size (S : Finset ℕ) (T : Tup) : ℕ := ∑ n ∈ S, n * ∑ i, T n i
def wsum (S : Finset ℕ) (T : Tup) : ZMod 5 := ∑ i : ZMod 5, i * (comp S T i : ZMod 5)

/-- The set `X` of the lemma, for the set of part sizes `S`. -/
def X (S : Finset ℕ) : Set Tup :=
  {T | (∀ n, T n ≠ 0 ↔ n ∈ S) ∧ (∀ n ∈ S, 0 < n) ∧ (∀ n ∈ S, ∃ i, T n i = 0) ∧ 2 ≤ S.card ∧
    ¬ 5 ∣ size S T ∧ wsum S T = 0}

lemma sum_rot (c : ZMod 5) (v : Vec) : ∑ i, rot c v i = ∑ i, v i :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

lemma rot_rot (a b : ZMod 5) (v : Vec) : rot a (rot b v) = rot (a + b) v := by
  funext i; simp only [rot]; ring_nf

lemma rot_zero (v : Vec) : rot 0 v = v := by funext i; simp [rot]

lemma rho_rho (a b : ZMod 5) (T : Tup) : rho a (rho b T) = rho (a + b) T := by
  funext n; simp only [rho, rot_rot]

lemma rho_zero (T : Tup) : rho 0 T = T := by funext n; simp [rho, rot_zero]

lemma rho_tau (c : ZMod 5) (s : ℕ) (T : Tup) : rho c (tau s T) = tau s (rho c T) := by
  funext n; simp only [rho, tau]; split_ifs <;> simp only [rot_rot, add_comm]

lemma tau_iter (s : ℕ) (T : Tup) (r : ℕ) :
    (tau s)^[r] T = fun n => if n = s then rot (-(r : ZMod 5)) (T n) else T n := by
  induction r with
  | zero => funext n; split_ifs <;> simp [rot_zero]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext n; simp only [tau]; split_ifs <;> simp only [rot_rot]; push_cast; ring_nf

lemma size_rho (S : Finset ℕ) (c : ZMod 5) (T : Tup) : size S (rho c T) = size S T := by
  simp only [size, rho, sum_rot]

lemma size_tau (S : Finset ℕ) (s : ℕ) (T : Tup) : size S (tau s T) = size S T := by
  unfold size tau
  refine sum_congr rfl (fun n _ => ?_)
  split_ifs <;> simp only [sum_rot]

lemma comp_rho (S : Finset ℕ) (c : ZMod 5) (T : Tup) (i : ZMod 5) : comp S (rho c T) i = comp S T (i + c) := rfl

lemma size_eq_comp (S : Finset ℕ) (T : Tup) : size S T = ∑ i, comp S T i := by
  simp only [size, comp, mul_sum]; exact sum_comm

lemma wsum_rho (S : Finset ℕ) (c : ZMod 5) (T : Tup) : wsum S (rho c T) = wsum S T - c * size S T := by
  have h : wsum S (rho c T) = ∑ j : ZMod 5, (j - c) * (comp S T j : ZMod 5) := by
    unfold wsum
    simp only [comp_rho]
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun i => by simp)
  rw [h, size_eq_comp]
  push_cast
  simp only [sub_mul, sum_sub_distrib, mul_sum, wsum]

/-- `σ₁`: shift the vector of the smallest size, then rotate the components to make `wsum = 0`. -/
noncomputable def sigma (S : Finset ℕ) (s : ℕ) (T : Tup) : Tup :=
  rho (wsum S (tau s T) * ((size S T : ℕ) : ZMod 5)⁻¹) (tau s T)

lemma size_sigma (S : Finset ℕ) (s : ℕ) (T : Tup) : size S (sigma S s T) = size S T := by
  rw [sigma, size_rho, size_tau]

lemma unit_of_not_dvd {k : ℕ} (h : ¬ 5 ∣ k) : ((k : ℕ) : ZMod 5) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff]

lemma wsum_sigma (S : Finset ℕ) (s : ℕ) (T : Tup) (h : ¬ 5 ∣ size S T) : wsum S (sigma S s T) = 0 := by
  rw [sigma, wsum_rho, size_tau, mul_assoc, inv_mul_cancel₀ (unit_of_not_dvd h), mul_one, sub_self]

lemma rot_eq_zero (c : ZMod 5) (v : Vec) : rot c v = 0 ↔ v = 0 := by
  constructor
  · intro h; funext i; have := congrFun h (i - c); simpa [rot] using this
  · intro h; subst h; rfl

lemma exists_zero_rot (c : ZMod 5) {v : Vec} (h : ∃ i, v i = 0) : ∃ i, rot c v i = 0 := by
  obtain ⟨i, hi⟩ := h; exact ⟨i - c, by simp [rot, hi]⟩

theorem sigma_mem {S : Finset ℕ} (hS : S.Nonempty) {T : Tup} (hT : T ∈ X S) : sigma S (S.min' hS) T ∈ X S := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT
  have key : ∀ n, ∃ c, sigma S (S.min' hS) T n = rot c (T n) := by
    intro n
    simp only [sigma, rho, tau]
    split_ifs
    · exact ⟨_, rot_rot _ _ _⟩
    · exact ⟨_, rfl⟩
  refine ⟨fun n => ?_, h2, fun n hn => ?_, h4, by rwa [size_sigma], wsum_sigma S _ T h5⟩
  · obtain ⟨c, hc⟩ := key n; rw [hc, Ne, rot_eq_zero]; exact h1 n
  · obtain ⟨c, hc⟩ := key n; rw [hc]; exact exists_zero_rot c (h3 n hn)

lemma sigma_iter (S : Finset ℕ) (s : ℕ) (T : Tup) (r : ℕ) : ∃ C, (sigma S s)^[r] T = rho C ((tau s)^[r] T) := by
  induction r with
  | zero => exact ⟨0, by simp [rho_zero]⟩
  | succ r ih =>
    obtain ⟨C, hC⟩ := ih
    rw [Function.iterate_succ_apply', hC, sigma, ← rho_tau, rho_rho, ← Function.iterate_succ_apply' (f := tau s)]
    exact ⟨_, rfl⟩

lemma rot_const_of_fixed {C : ZMod 5} (hC : C ≠ 0) {v : Vec} (h : rot C v = v) : ∀ i j, v i = v j := by
  have step : ∀ (k : ℕ) i, v (i + (k : ZMod 5) * C) = v i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      have := congrFun h (i + (k : ZMod 5) * C)
      simp only [rot] at this
      push_cast
      rw [show i + ((k : ZMod 5) + 1) * C = i + (k : ZMod 5) * C + C by ring, this, ih]
  intro i j
  have := step (((j - i) * C⁻¹ : ZMod 5).val) i
  rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hC, mul_one, add_sub_cancel] at this
  exact this.symm

lemma not_const {v : Vec} (h0 : ∃ i, v i = 0) (hne : v ≠ 0) : ¬ ∀ i j, v i = v j := by
  intro hc
  obtain ⟨i, hi⟩ := h0
  exact hne (funext fun j => by rw [← hc i j, hi]; rfl)

theorem sigma_pow_ne {S : Finset ℕ} (hS : S.Nonempty) {T : Tup} (hT : T ∈ X S) {r : ℕ} (hr : ¬ 5 ∣ r) :
    (sigma S (S.min' hS))^[r] T ≠ T := by
  obtain ⟨h1, -, h3, h4, -, -⟩ := hT
  obtain ⟨C, hC⟩ := sigma_iter S (S.min' hS) T r
  intro hfix
  rw [hC, tau_iter] at hfix
  obtain ⟨n, hn, hns⟩ : ∃ n ∈ S, n ≠ S.min' hS := by
    by_contra hall
    push Not at hall
    have : S ⊆ {S.min' hS} := fun x hx => mem_singleton.2 (hall x hx)
    have := card_le_card this
    rw [card_singleton] at this; omega
  have hnC := congrFun hfix n
  simp only [rho, ite_eq_right hns] at hnC
  have hC0 : C = 0 := by
    by_contra hC0
    exact not_const (h3 n hn) ((h1 n).2 hn) (rot_const_of_fixed hC0 hnC)
  subst hC0
  have hs := congrFun hfix (S.min' hS)
  simp only [rho, ite_true, rot_zero] at hs
  have hr0 : -((r : ℕ) : ZMod 5) ≠ 0 := by
    rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]; exact hr
  exact not_const (h3 _ (S.min'_mem hS)) ((h1 _).2 (S.min'_mem hS)) (rot_const_of_fixed hr0 hs)

theorem sigma_pow_five {S : Finset ℕ} (hS : S.Nonempty) {T : Tup} (hT : T ∈ X S) :
    (sigma S (S.min' hS))^[5] T = T := by
  have h5 := hT.2.2.2.2.1
  have h6 := hT.2.2.2.2.2
  obtain ⟨C, hC⟩ := sigma_iter S (S.min' hS) T 5
  have htau : (tau (S.min' hS))^[5] T = T := by
    rw [tau_iter]; funext n
    split_ifs
    · have : -((5 : ℕ) : ZMod 5) = 0 := by decide
      rw [this, rot_zero]
    · rfl
  rw [htau] at hC
  have hw : wsum S ((sigma S (S.min' hS))^[5] T) = 0 := by
    rw [Function.iterate_succ_apply']
    apply wsum_sigma
    have : ∀ k, size S ((sigma S (S.min' hS))^[k] T) = size S T := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', size_sigma, ih]
    rw [this]; exact h5
  rw [hC, wsum_rho, h6, zero_sub, neg_eq_zero] at hw
  have hC0 : C = 0 := (mul_eq_zero.1 hw).resolve_right (unit_of_not_dvd h5)
  rw [hC, hC0, rho_zero]

end Free
