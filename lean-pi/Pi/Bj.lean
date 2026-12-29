import Pi.PropR
/-!
`B_j(q) = Σ_{5∤t} (Σ_{k∣t} ψ_j(k)) q^t` equals `ψ₁ T₁ + ψ₂ T₂` (`ψ_j` odd modulo 5), with `T_a = Σ_b (S(a,b) − S(5−a,5−b))`
the double sums of `Kron.Tk`: the first line of the proof of `lem:Bdiss`. Row 7, round 77 (17/12/2026).
-/
open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Pi

/-- Indicator of a proposition, as an integer. -/
def indZ (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

lemma coeff_X_pow_toNat (z : ℤ) (hz : 0 ≤ z) (t : ℕ) :
    coeff t ((X : ℤ⟦X⟧) ^ z.toNat) = indZ (z = t) := by
  rw [coeff_X_pow, indZ]
  by_cases h : z = t
  · rw [if_pos (by rw [h]; simp), if_pos h]
  · rw [if_neg (fun h' => h (by omega)), if_neg h]

lemma coeff_kz {a b : ℕ} (ha4 : a ≤ 4) (hb4 : b ≤ 4) (t : ℕ) (p : ℤ × ℤ) :
    coeff t (Kron.kz 5 a b p)
      = indZ (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ((a : ℤ) + 5 * p.1) * (b + 5 * p.2) = t)
        - indZ (p.1 < 0 ∧ p.2 < 0 ∧ ((a : ℤ) + 5 * p.1) * (b + 5 * p.2) = t) := by
  obtain ⟨n, m⟩ := p
  simp only [Kron.kz, Nat.cast_ofNat]
  by_cases hP : 0 ≤ n ∧ 0 ≤ m
  · have hpos : 0 ≤ ((a : ℤ) + 5 * n) * (b + 5 * m) := by apply mul_nonneg <;> omega
    rw [if_pos hP, coeff_X_pow_toNat _ hpos]
    have h2 : ¬ (n < 0 ∧ m < 0 ∧ ((a : ℤ) + 5 * n) * (b + 5 * m) = t) := fun h => by omega
    simp only [indZ, if_neg h2, sub_zero]
    by_cases ht : ((a : ℤ) + 5 * n) * (b + 5 * m) = t
    · rw [if_pos ht, if_pos ⟨hP.1, hP.2, ht⟩]
    · rw [if_neg ht, if_neg (fun h => ht h.2.2)]
  · have h1 : ¬ (0 ≤ n ∧ 0 ≤ m ∧ ((a : ℤ) + 5 * n) * (b + 5 * m) = t) := fun h => hP ⟨h.1, h.2.1⟩
    rw [if_neg hP]
    simp only [indZ, if_neg h1, zero_sub]
    by_cases hN : n < 0 ∧ m < 0
    · have hpos : 0 ≤ ((a : ℤ) + 5 * n) * (b + 5 * m) :=
        le_of_lt (mul_pos_of_neg_of_neg (by omega) (by omega))
      rw [if_pos hN, map_neg, coeff_X_pow_toNat _ hpos, indZ]
      by_cases ht : ((a : ℤ) + 5 * n) * (b + 5 * m) = t
      · rw [if_pos ht, if_pos ⟨hN.1, hN.2, ht⟩]
      · rw [if_neg ht, if_neg (fun h => ht h.2.2)]
    · rw [if_neg hN, if_neg (fun h => hN ⟨h.1, h.2.1⟩)]; simp

/-- The divisors `k` of `t` with `k ≡ c`, `t/k ≡ d (mod 5)`. -/
def Fset (c d t : ℕ) : Finset ℕ := t.divisors.filter fun k => k % 5 = c ∧ (t / k) % 5 = d

/-- `k ↦ (n, m)` with `k = c + 5n`, `t/k = d + 5m`. -/
def jmap (c d t : ℕ) (k : ℕ) : ℤ × ℤ := (((k : ℤ) - c) / 5, (((t / k : ℕ) : ℤ) - d) / 5)

lemma pos_mem {c d : ℕ} (hc : 1 ≤ c) (hc4 : c ≤ 4) (hd : 1 ≤ d) (hd4 : d ≤ 4) (t : ℕ) (p : ℤ × ℤ)
    (hp : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ((c : ℤ) + 5 * p.1) * (d + 5 * p.2) = t) : p ∈ (Fset c d t).image (jmap c d t) := by
  set F := Fset c d t with hF
  set j := jmap c d t with hj
  revert hp
  rcases p with ⟨n, m⟩
  rintro ⟨hn, hm, ht⟩
  · rw [mem_image]
    obtain ⟨k, hK⟩ : ∃ k : ℕ, (k : ℤ) = c + 5 * n := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨l, hL⟩ : ∃ l : ℕ, (l : ℤ) = d + 5 * m := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have htkl : t = k * l := by
      have : ((t : ℕ) : ℤ) = (k : ℤ) * (l : ℤ) := by rw [hK, hL, ht]
      exact_mod_cast this
    have hk0 : 0 < k := by omega
    have hdiv : t / k = l := by rw [htkl, Nat.mul_div_cancel_left _ hk0]
    refine ⟨k, ?_, ?_⟩
    · rw [hF, Fset, mem_filter, Nat.mem_divisors]
      refine ⟨⟨⟨l, htkl⟩, ?_⟩, by omega, by rw [hdiv]; omega⟩
      rw [htkl]; exact Nat.mul_ne_zero (by omega) (by omega)
    · rw [hj, jmap]; simp only [hdiv, Prod.mk.injEq]; omega

lemma summable_indZ_pos {c d : ℕ} (hc : 1 ≤ c) (hc4 : c ≤ 4) (hd : 1 ≤ d) (hd4 : d ≤ 4) (t : ℕ) :
    Summable fun p : ℤ × ℤ => indZ (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ((c : ℤ) + 5 * p.1) * (d + 5 * p.2) = t) :=
  summable_of_ne_finset_zero (s := (Fset c d t).image (jmap c d t)) fun p hp => by
    rw [indZ, if_neg (fun h => hp (pos_mem hc hc4 hd hd4 t p h))]

lemma tsum_pos {c d : ℕ} (hc : 1 ≤ c) (hc4 : c ≤ 4) (hd : 1 ≤ d) (hd4 : d ≤ 4) (t : ℕ) :
    ∑' p : ℤ × ℤ, indZ (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ((c : ℤ) + 5 * p.1) * (d + 5 * p.2) = t)
      = ∑ k ∈ t.divisors, indZ (k % 5 = c ∧ (t / k) % 5 = d) := by
  set F := Fset c d t with hF
  set j := jmap c d t with hj
  have key := pos_mem hc hc4 hd hd4 t
  have back : ∀ k ∈ F, 0 ≤ (j k).1 ∧ 0 ≤ (j k).2 ∧ ((c : ℤ) + 5 * (j k).1) * (d + 5 * (j k).2) = t := by
    intro k hk
    rw [hF, Fset, mem_filter, Nat.mem_divisors] at hk
    obtain ⟨⟨hkt, ht0⟩, hkc, hkd⟩ := hk
    have hmul : k * (t / k) = t := Nat.mul_div_cancel' hkt
    simp only [hj, jmap]
    generalize t / k = l at hkd hmul ⊢
    have h1 : (c : ℤ) + 5 * (((k : ℤ) - c) / 5) = k := by omega
    have h2 : (d : ℤ) + 5 * (((l : ℤ) - d) / 5) = l := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [h1, h2]
    exact_mod_cast hmul
  have hinj : Set.InjOn j F := by
    intro k1 hk1 k2 hk2 h
    rw [hF, Fset, coe_filter] at hk1 hk2
    obtain ⟨_, hc1, _⟩ := hk1
    obtain ⟨_, hc2, _⟩ := hk2
    have := congrArg Prod.fst h
    simp only [hj, jmap] at this
    omega
  rw [tsum_eq_sum (s := F.image j) (fun p hp => by
    rw [indZ, if_neg (fun h => hp (key p h))])]
  rw [sum_image (fun k1 hk1 k2 hk2 h => hinj hk1 hk2 h)]
  rw [sum_congr rfl (fun k hk => by rw [indZ, if_pos (back k hk)])]
  simp only [indZ]
  rw [← sum_filter, hF, Fset]

/-- `(n, m) ↦ (−n−1, −m−1)`. -/
def negE : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (-p.1 - 1, -p.2 - 1)
  invFun p := (-p.1 - 1, -p.2 - 1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma neg_eq {a b : ℕ} (ha4 : a ≤ 4) (hb4 : b ≤ 4) (t : ℕ) (p : ℤ × ℤ) :
    indZ ((negE p).1 < 0 ∧ (negE p).2 < 0 ∧ ((a : ℤ) + 5 * (negE p).1) * (b + 5 * (negE p).2) = t)
      = indZ (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (((5 - a : ℕ) : ℤ) + 5 * p.1) * (((5 - b : ℕ) : ℤ) + 5 * p.2) = t) := by
  have e : ((a : ℤ) + 5 * (-p.1 - 1)) * (b + 5 * (-p.2 - 1))
      = (((5 - a : ℕ) : ℤ) + 5 * p.1) * (((5 - b : ℕ) : ℤ) + 5 * p.2) := by
    have h1 : ((5 - a : ℕ) : ℤ) = 5 - a := by omega
    have h2 : ((5 - b : ℕ) : ℤ) = 5 - b := by omega
    rw [h1, h2]; ring
  simp only [negE, Equiv.coe_fn_mk, e, indZ]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩

/-- The coefficient of `q^t` in `S(a,b) − S(5−a,5−b)` (`Kron.Tk a b`). -/
theorem coeff_Tk {a b : ℕ} (ha : 1 ≤ a) (ha4 : a ≤ 4) (hb : 1 ≤ b) (hb4 : b ≤ 4) (t : ℕ) :
    coeff t (Kron.Tk a b) = ∑ k ∈ t.divisors,
      (indZ (k % 5 = a ∧ (t / k) % 5 = b) - indZ (k % 5 = 5 - a ∧ (t / k) % 5 = 5 - b)) := by
  have hS := (Kron.kz_LF (M := 5) ha hb (by omega) (by omega)).summable
  rw [Kron.Tk, Kron.coeff_tsum hS]
  simp_rw [coeff_kz ha4 hb4 t]
  have hN : Summable fun p : ℤ × ℤ =>
      indZ (p.1 < 0 ∧ p.2 < 0 ∧ ((a : ℤ) + 5 * p.1) * (b + 5 * p.2) = t) := by
    rw [← negE.summable_iff]
    simp_rw [Function.comp_def, neg_eq ha4 hb4 t]
    exact summable_indZ_pos (by omega) (by omega) (by omega) (by omega) t
  rw [Summable.tsum_sub (summable_indZ_pos ha ha4 hb hb4 t) hN, tsum_pos ha ha4 hb hb4 t,
    ← negE.tsum_eq]
  simp_rw [neg_eq ha4 hb4 t]
  rw [tsum_pos (by omega) (by omega) (by omega) (by omega) t, ← sum_sub_distrib]

section Bj
variable {R : Type*} [CommRing R]

local notation "φ" => PowerSeries.map (Int.castRingHom R)
local notation "ex5" => PowerSeries.expand 5 (by norm_num : (5 : ℕ) ≠ 0)

/-- `ψ_j` on the residues modulo 5, odd: `ψ(1) = ψ₁`, `ψ(2) = ψ₂`, `ψ(3) = −ψ₂`, `ψ(4) = −ψ₁`, `ψ(0) = 0`. -/
def psiR (ψ₁ ψ₂ : R) : ℕ → R
  | 1 => ψ₁
  | 2 => ψ₂
  | 3 => -ψ₂
  | 4 => -ψ₁
  | _ => 0

/-- `B_j(q) = Σ_{5∤t} (Σ_{k∣t} ψ_j(k)) q^t` (the definition in the proof of Theorem C125). -/
noncomputable def Bser (ψ₁ ψ₂ : R) : PowerSeries R :=
  PowerSeries.mk fun t => if 5 ∣ t then 0 else ∑ k ∈ t.divisors, psiR ψ₁ ψ₂ (k % 5)

lemma Icc14 : (Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide

lemma sum14 {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∑ b ∈ Icc 1 4, f b = f 1 + f 2 + f 3 + f 4 := by
  rw [Icc14, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  abel

lemma per_k (ψ₁ ψ₂ : R) (k l : ℕ) (P : Prop) [Decidable P] (hP : P ↔ k % 5 = 0 ∨ l % 5 = 0) :
    (if P then 0 else psiR ψ₁ ψ₂ (k % 5))
      = ψ₁ * ((∑ b ∈ Icc 1 4, (indZ (k % 5 = 1 ∧ l % 5 = b) - indZ (k % 5 = 5 - 1 ∧ l % 5 = 5 - b)) : ℤ) : R)
        + ψ₂ * ((∑ b ∈ Icc 1 4, (indZ (k % 5 = 2 ∧ l % 5 = b) - indZ (k % 5 = 5 - 2 ∧ l % 5 = 5 - b)) : ℤ) : R) := by
  have hk : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hl : l % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize k % 5 = x at *
  generalize l % 5 = y at *
  rw [sum14, sum14]
  interval_cases x <;> interval_cases y <;> simp [hP, psiR, indZ]

/-- **The first line of the proof of `lem:Bdiss`**: `B_j = ψ₁ T₁ + ψ₂ T₂` with `T_a = Σ_{b=1}^4 (S(a,b) − S(5−a,5−b))`,
for every commutative ring and every `ψ₁, ψ₂` (`ψ_j` odd modulo 5). -/
theorem Bser_eq (ψ₁ ψ₂ : R) :
    Bser ψ₁ ψ₂ = PowerSeries.C ψ₁ * φ (Kron.Tk 1 1 + Kron.Tk 1 2 + Kron.Tk 1 3 + Kron.Tk 1 4)
      + PowerSeries.C ψ₂ * φ (Kron.Tk 2 1 + Kron.Tk 2 2 + Kron.Tk 2 3 + Kron.Tk 2 4) := by
  ext t
  have hT : ∀ a, 1 ≤ a → a ≤ 2 → coeff t (Kron.Tk a 1 + Kron.Tk a 2 + Kron.Tk a 3 + Kron.Tk a 4)
      = ∑ k ∈ t.divisors, ∑ b ∈ Icc 1 4,
          (indZ (k % 5 = a ∧ (t / k) % 5 = b) - indZ (k % 5 = 5 - a ∧ (t / k) % 5 = 5 - b)) := by
    intro a ha ha2
    rw [sum_comm, Icc14]
    simp only [map_add, coeff_Tk ha (by omega) (by norm_num : 1 ≤ 1) (by norm_num) t,
      coeff_Tk ha (by omega) (by norm_num : 1 ≤ 2) (by norm_num) t,
      coeff_Tk ha (by omega) (by norm_num : 1 ≤ 3) (by norm_num) t,
      coeff_Tk ha (by omega) (by norm_num : 1 ≤ 4) (by norm_num) t]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    ring
  rw [map_add, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, hT 1 le_rfl (by norm_num),
    hT 2 (by norm_num) le_rfl, Bser, coeff_mk]
  have hL : (if 5 ∣ t then 0 else ∑ k ∈ t.divisors, psiR ψ₁ ψ₂ (k % 5))
      = ∑ k ∈ t.divisors, (if 5 ∣ t then 0 else psiR ψ₁ ψ₂ (k % 5)) := by
    split_ifs <;> simp
  rw [hL, sum_congr rfl (fun k hk => per_k ψ₁ ψ₂ k (t / k) (5 ∣ t) (by
    rw [Nat.mem_divisors] at hk
    rw [← Nat.mul_div_cancel' hk.1, Nat.Prime.dvd_mul Nat.prime_five, Nat.dvd_iff_mod_eq_zero,
      Nat.dvd_iff_mod_eq_zero, Nat.mul_div_cancel' hk.1]))]
  simp only [eq_intCast, Int.cast_sum, mul_sum, ← sum_add_distrib]

/-- **Lemma K (`lem:Bdiss`) from the definition of `B_j`**: `B_j(q) = Σ_{s=1}^4 q^s B_s(q⁵)` with
`B_s = ψ₁ bK 1 s + ψ₂ bK 2 s`, that is `E(x⁵)²` times `ψ₁G²/H`, `(ψ₁+ψ₂)G`, `(ψ₁−ψ₂)H`, `ψ₂H²/G` (`x = q⁵`). -/
theorem lemmaK_Bser (ψ₁ ψ₂ : R) :
    Bser ψ₁ ψ₂ = ∑ s ∈ Icc 1 4, PowerSeries.X ^ s
      * (PowerSeries.C ψ₁ * φ (ex5 (bK 1 s)) + PowerSeries.C ψ₂ * φ (ex5 (bK 2 s))) := by
  rw [Bser_eq, lemmaK_dissect 1 (Or.inl rfl), lemmaK_dissect 2 (Or.inr rfl), map_sum, map_sum, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [map_mul, map_mul, map_pow, PowerSeries.map_X]
  ring

end Bj

end Pi
