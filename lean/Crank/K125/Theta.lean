import Mathlib
/-! Theorem C3 (round 125, 13/12/2026), algebraic part: the maps theta_0..theta_4 of GKS 1990 (5.1) on n-vectors of
5-cores (n_0 + ... + n_4 = 0, size = (5/2) sum n_k^2 + sum k n_k) preserve the hyperplane, send size m to 5m + 4,
have GKS crank 4n_0 + n_1 + n_3 + 4n_4 = 3i (mod 5), are injective, and have pairwise disjoint images. -/
namespace Crank.K125.Theta

@[ext] structure V5 where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ

def sum (v : V5) : ℤ := v.a0 + v.a1 + v.a2 + v.a3 + v.a4

/-- twice the size of the 5-core with n-vector v -/
def size2 (v : V5) : ℤ :=
  5 * (v.a0 ^ 2 + v.a1 ^ 2 + v.a2 ^ 2 + v.a3 ^ 2 + v.a4 ^ 2) + 2 * (v.a1 + 2 * v.a2 + 3 * v.a3 + 4 * v.a4)

def crank (v : V5) : ℤ := 4 * v.a0 + v.a1 + v.a3 + 4 * v.a4

def theta : Fin 5 → ℤ → ℤ → ℤ → ℤ → V5
  | 0, m1, m2, m3, m4 => ⟨m1 + 2 * m2 + 2 * m4 + 1, -m1 - m2 + m3 + m4 + 1, 2 * m1 + m2 + 2 * m3,
      -2 * m2 - 2 * m3 - m4 - 1, -2 * m1 - m3 - 2 * m4 - 1⟩
  | 1, m1, m2, m3, m4 => ⟨2 * m1 + 2 * m4 + 1 + m3, -1 - m2 - 2 * m3 - 2 * m4, -2 * m1 - 2 * m2 - m4,
      m1 + 2 * m2 + 2 * m3, -m1 + m2 + m4 - m3⟩
  | 2, m1, m2, m3, m4 => ⟨m1 - m2 - m4 + m3, 2 * m2 + m4 + 1 + 2 * m3, -m1 - 2 * m4 - 1 - 2 * m3,
      -2 * m1 - 2 * m2 - m3, 2 * m1 + m2 + 2 * m4⟩
  | 3, m1, m2, m3, m4 => ⟨-2 * m1 - m2 - 2 * m4, -m1 - 2 * m2 - 2 * m3, 2 * m2 + 2 * m4 + 1 + m3,
      m1 + m2 - m4 - 1 - m3, 2 * m1 + 2 * m3 + m4⟩
  | 4, m1, m2, m3, m4 => ⟨-2 * m1 - m4 - 2 * m3, 2 * m1 + 2 * m2 + m3, m1 - m2 + m4 - m3,
      m2 + 2 * m4 + 1 + 2 * m3, -m1 - 2 * m2 - 2 * m4 - 1⟩

/-- the core with n-vector (-(m1+m2+m3+m4), m1, m2, m3, m4) -/
def core (m1 m2 m3 m4 : ℤ) : V5 := ⟨-(m1 + m2 + m3 + m4), m1, m2, m3, m4⟩

theorem theta_sum (i : Fin 5) (m1 m2 m3 m4 : ℤ) : sum (theta i m1 m2 m3 m4) = 0 := by
  fin_cases i <;> simp [theta, sum] <;> ring

theorem theta_size (i : Fin 5) (m1 m2 m3 m4 : ℤ) :
    size2 (theta i m1 m2 m3 m4) = 5 * size2 (core m1 m2 m3 m4) + 8 := by
  fin_cases i <;> simp [theta, size2, core] <;> ring

theorem theta_crank (i : Fin 5) (m1 m2 m3 m4 : ℤ) :
    crank (theta i m1 m2 m3 m4) % 5 = (3 * (i : ℤ)) % 5 := by
  fin_cases i <;> simp [theta, crank] <;> omega

theorem theta_inj (i : Fin 5) (m1 m2 m3 m4 n1 n2 n3 n4 : ℤ)
    (h : theta i m1 m2 m3 m4 = theta i n1 n2 n3 n4) : m1 = n1 ∧ m2 = n2 ∧ m3 = n3 ∧ m4 = n4 := by
  fin_cases i <;> simp [theta, V5.ext_iff] at h <;> omega

theorem theta_disjoint (i j : Fin 5) (m1 m2 m3 m4 n1 n2 n3 n4 : ℤ)
    (h : theta i m1 m2 m3 m4 = theta j n1 n2 n3 n4) : i = j := by
  have hi := theta_crank i m1 m2 m3 m4
  have hj := theta_crank j n1 n2 n3 n4
  rw [h] at hi
  fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> omega

/-! ## Lemma E25 of the article: the inverse `γ` and the two steps of the case `5 ∣ |Q|`

`thetaInv i` is the explicit inverse of `θ_i` (denominator 5). On the hyperplane, `θ_i` maps onto the vectors with
`lin ≡ 4` and crank `≡ 3i (mod 5)` (`theta_thetaInv`); `lin ≡ 4` follows from the size being `≡ 4 (mod 5)`
(`lin_of_size2`). `gamma` is `θ_i⁻¹` with `i ≡ 2·crank`, and `(a, b, μ) ↦ θ_{2a}(θ_{2b} μ)` is inverted by
`c ↦ (crank c, crank γc, γ²c)` (`e25_left`, `e25_right`). `rot_weighted` is the rotation of the 5-quotient. -/

def lin (v : V5) : ℤ := v.a1 + 2 * v.a2 + 3 * v.a3 + 4 * v.a4

/-- `θ_i` read on a vector of the hyperplane through its coordinates `1, …, 4` -/
def th (i : Fin 5) (v : V5) : V5 := theta i v.a1 v.a2 v.a3 v.a4

def thetaInv : Fin 5 → V5 → V5
  | 0, n => core ((-n.a1 + n.a2 + n.a3 - n.a4 + 1) / 5) ((-2 * n.a1 - n.a2 - 2 * n.a3) / 5)
      ((2 * n.a1 + 2 * n.a2 + n.a4 - 1) / 5) ((-2 * n.a2 - n.a3 - 2 * n.a4 - 3) / 5)
  | 1, n => core ((-2 * n.a2 - n.a3 - 2 * n.a4) / 5) ((n.a1 + 2 * n.a3 + 2 * n.a4 + 1) / 5)
      ((-n.a1 + n.a2 + n.a3 - n.a4 - 1) / 5) ((-2 * n.a1 - n.a2 - 2 * n.a3 - 2) / 5)
  | 2, n => core ((-2 * n.a1 - n.a2 - 2 * n.a3 + 1) / 5) ((2 * n.a1 + 2 * n.a2 + n.a4) / 5)
      ((-2 * n.a2 - n.a3 - 2 * n.a4 - 2) / 5) ((n.a1 + 2 * n.a3 + 2 * n.a4 - 1) / 5)
  | 3, n => core ((n.a1 + 2 * n.a3 + 2 * n.a4 + 2) / 5) ((-n.a1 + n.a2 + n.a3 - n.a4) / 5)
      ((-2 * n.a1 - n.a2 - 2 * n.a3 - 1) / 5) ((2 * n.a1 + 2 * n.a2 + n.a4 - 2) / 5)
  | 4, n => core ((2 * n.a1 + 2 * n.a2 + n.a4 + 1) / 5) ((-2 * n.a2 - n.a3 - 2 * n.a4 - 1) / 5)
      ((n.a1 + 2 * n.a3 + 2 * n.a4) / 5) ((-n.a1 + n.a2 + n.a3 - n.a4 - 2) / 5)

theorem thetaInv_sum (i : Fin 5) (n : V5) : sum (thetaInv i n) = 0 := by
  fin_cases i <;> simp [thetaInv, core, sum] <;> ring

theorem th_sum (i : Fin 5) (v : V5) : sum (th i v) = 0 := theta_sum i _ _ _ _

theorem th_crank (i : Fin 5) (v : V5) : crank (th i v) % 5 = (3 * (i : ℤ)) % 5 := theta_crank i _ _ _ _

theorem th_size (i : Fin 5) (v : V5) (hv : sum v = 0) : size2 (th i v) = 5 * size2 v + 8 := by
  have h := theta_size i v.a1 v.a2 v.a3 v.a4
  have hc : core v.a1 v.a2 v.a3 v.a4 = v := by
    obtain ⟨a0, a1, a2, a3, a4⟩ := v
    simp only [sum] at hv
    simp only [core, V5.mk.injEq, and_true]
    omega
  rwa [hc] at h

/-- `θ_i⁻¹ ∘ θ_i = id` on the hyperplane. -/
theorem thetaInv_th (i : Fin 5) (v : V5) (hv : sum v = 0) : thetaInv i (th i v) = v := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := v
  simp only [sum] at hv
  fin_cases i <;> simp [th, theta, thetaInv, core, V5.mk.injEq] <;> omega

/-- `θ_i ∘ θ_i⁻¹ = id` on the vectors of the hyperplane with `lin ≡ 4` and crank `≡ 3i`: the image of `θ_i` is the
whole coset (the lattice-index argument of the article, here by the explicit inverse). -/
theorem th_thetaInv (i : Fin 5) (n : V5) (hv : sum n = 0) (hl : (lin n - 4) % 5 = 0)
    (hc : (crank n - 3 * (i : ℤ)) % 5 = 0) : th i (thetaInv i n) = n := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := n
  simp only [sum, lin, crank] at hv hl hc
  fin_cases i <;> simp [th, theta, thetaInv, core, V5.mk.injEq] at hc ⊢ <;> omega

/-- The size of a vector of the hyperplane is `≡ lin (mod 5)`: size `≡ 4` gives `lin ≡ 4`. -/
theorem lin_of_size2 (n : V5) (hv : sum n = 0) (m : ℤ) (h : size2 n = 2 * (5 * m + 4)) : (lin n - 4) % 5 = 0 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := n
  simp only [sum] at hv
  have ha0 : a0 = -(a1 + a2 + a3 + a4) := by omega
  subst ha0
  simp only [size2, lin] at h ⊢
  have e : (-(a1 + a2 + a3 + a4)) ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 =
      2 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4) := by ring
  rw [e] at h
  generalize a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4 = q at h
  omega

/-- the index `i ≡ 2·crank (mod 5)`, so that `3i ≡ crank` -/
def gIdx (n : V5) : Fin 5 := ⟨((2 * crank n) % 5).toNat, by omega⟩

/-- `γ = θ_i⁻¹` with `i ≡ 2·crank`: well defined on the vectors of the hyperplane of size `≡ 4 (mod 5)`. -/
def gamma (n : V5) : V5 := thetaInv (gIdx n) n

theorem gIdx_crank (n : V5) : (crank n - 3 * ((gIdx n : Fin 5) : ℤ)) % 5 = 0 := by
  simp only [gIdx]
  omega

theorem th_gamma (n : V5) (hv : sum n = 0) (m : ℤ) (h : size2 n = 2 * (5 * m + 4)) : th (gIdx n) (gamma n) = n :=
  th_thetaInv _ n hv (lin_of_size2 n hv m h) (gIdx_crank n)

theorem gamma_sum (n : V5) : sum (gamma n) = 0 := thetaInv_sum _ n

/-- `γ` lowers the size from `5m + 4` to `m`. -/
theorem gamma_size (n : V5) (hv : sum n = 0) (m : ℤ) (h : size2 n = 2 * (5 * m + 4)) : size2 (gamma n) = 2 * m := by
  have h1 := th_size (gIdx n) (gamma n) (gamma_sum n)
  rw [th_gamma n hv m h, h] at h1
  omega

/-- the index `2a (mod 5)` -/
def dbl (a : Fin 5) : Fin 5 := ⟨(2 * (a : ℕ)) % 5, by omega⟩

theorem crank_th_dbl (a : Fin 5) (v : V5) : crank (th (dbl a) v) % 5 = (a : ℤ) := by
  have h := th_crank (dbl a) v
  generalize crank (th (dbl a) v) = x at h ⊢
  have hd : ((dbl a : Fin 5) : ℤ) = (((2 * (a : ℕ)) % 5 : ℕ) : ℤ) := rfl
  rw [hd] at h
  have ha := a.isLt
  omega

theorem gIdx_th_dbl (a : Fin 5) (v : V5) : gIdx (th (dbl a) v) = dbl a := by
  have h := crank_th_dbl a v
  apply Fin.ext
  show ((2 * crank (th (dbl a) v)) % 5).toNat = (2 * (a : ℕ)) % 5
  generalize crank (th (dbl a) v) = x at h ⊢
  have ha := a.isLt
  omega

theorem gamma_th_dbl (a : Fin 5) (v : V5) (hv : sum v = 0) : gamma (th (dbl a) v) = v := by
  rw [gamma, gIdx_th_dbl, thetaInv_th _ v hv]

theorem th_gIdx (n : V5) : ∃ a : Fin 5, gIdx n = dbl a ∧ crank n % 5 = (a : ℤ) := by
  refine ⟨⟨(crank n % 5).toNat, by omega⟩, ?_, by simp only; omega⟩
  apply Fin.ext
  simp only [gIdx, dbl]
  omega

/-- **Case `5 ∣ |Q|` of Lemma E25, right inverse**: for every pair of residues `(a, b)` and every `μ` of size `j`,
`c = θ_{2a}(θ_{2b} μ)` has size `25j + 24`, crank `a`, `crank γc = b` and `γ²c = μ`. -/
theorem e25_right (a b : Fin 5) (μ : V5) (hμ : sum μ = 0) :
    sum (th (dbl a) (th (dbl b) μ)) = 0 ∧
    size2 (th (dbl a) (th (dbl b) μ)) = 25 * size2 μ + 48 ∧
    crank (th (dbl a) (th (dbl b) μ)) % 5 = (a : ℤ) ∧
    crank (gamma (th (dbl a) (th (dbl b) μ))) % 5 = (b : ℤ) ∧
    gamma (gamma (th (dbl a) (th (dbl b) μ))) = μ := by
  have h1 := th_sum (dbl b) μ
  refine ⟨th_sum _ _, ?_, crank_th_dbl a _, ?_, ?_⟩
  · rw [th_size _ _ h1, th_size _ _ hμ]; ring
  · rw [gamma_th_dbl a _ h1]; exact crank_th_dbl b μ
  · rw [gamma_th_dbl a _ h1, gamma_th_dbl b _ hμ]

/-- **Case `5 ∣ |Q|` of Lemma E25, left inverse**: every `c` of the hyperplane of size `25j + 24` is
`θ_{2a}(θ_{2b} γ²c)` with `a = crank c`, `b = crank γc`, and `γ²c` has size `j`. -/
theorem e25_left (c : V5) (hv : sum c = 0) (j : ℤ) (h : size2 c = 2 * (25 * j + 24)) :
    ∃ a b : Fin 5, crank c % 5 = (a : ℤ) ∧ crank (gamma c) % 5 = (b : ℤ) ∧
      size2 (gamma (gamma c)) = 2 * j ∧ th (dbl a) (th (dbl b) (gamma (gamma c))) = c := by
  have hc1 : size2 c = 2 * (5 * (5 * j + 4) + 4) := by rw [h]; ring
  have hg := gamma_size c hv (5 * j + 4) hc1
  have hgg := gamma_size (gamma c) (gamma_sum c) j hg
  obtain ⟨a, ha, hca⟩ := th_gIdx c
  obtain ⟨b, hb, hcb⟩ := th_gIdx (gamma c)
  refine ⟨a, b, hca, hcb, hgg, ?_⟩
  rw [← hb, th_gamma (gamma c) (gamma_sum c) j hg, ← ha, th_gamma c hv (5 * j + 4) hc1]

/-- **Case `5 ∤ |Q|` of Lemma E25**: the rotation `Q_i ↦ Q_{i-1}` of the 5-quotient adds `S = Σ |Q_i|` to
`Σ i |Q_i| (mod 5)`. -/
theorem rot_weighted (s : Fin 5 → ℤ) :
    (∑ i : Fin 5, (i : ℤ) * s (i - 1)) % 5 = (∑ i : Fin 5, (i : ℤ) * s i + ∑ i : Fin 5, s i) % 5 := by
  simp only [Fin.sum_univ_five]
  have h0 : (0 : Fin 5) - 1 = 4 := by decide
  have h1 : (1 : Fin 5) - 1 = 0 := by decide
  have h2 : (2 : Fin 5) - 1 = 1 := by decide
  have h3 : (3 : Fin 5) - 1 = 2 := by decide
  have h4 : (4 : Fin 5) - 1 = 3 := by decide
  rw [h0, h1, h2, h3, h4]
  have c0 : (((0 : Fin 5) : ℕ) : ℤ) = 0 := rfl
  have c1 : (((1 : Fin 5) : ℕ) : ℤ) = 1 := rfl
  have c2 : (((2 : Fin 5) : ℕ) : ℤ) = 2 := rfl
  have c3 : (((3 : Fin 5) : ℕ) : ℤ) = 3 := rfl
  have c4 : (((4 : Fin 5) : ℕ) : ℤ) = 4 := rfl
  rw [c0, c1, c2, c3, c4]
  omega

end Crank.K125.Theta
