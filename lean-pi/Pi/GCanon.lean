import Pi.GSpec
/-! # Theorem G, part 4: the primes, and the reduction to canonical vectors

`P₁ = 268430251`, `P₂ = 268429751` are primes `≡ 1 (mod 125)` and `g₁`, `g₂` have order 125 modulo them. If
`T(e • v) = 0` for every `e ≠ 0` (in both fields) then the same holds for a canonical vector (`reduce`): multiply by
the inverse of the first coordinate `≢ 0 (mod 5)` and sort the `b`-coordinates by the key of their base-5 digits
(low digit first). The vectors `≡ 0 (mod 5)` are excluded by `T(0) ≠ 0`. -/
namespace GT

open Finset GF

def P1 : ℕ := 268430251
def g1 : ℕ := 156922081
def P2 : ℕ := 268429751
def g2 : ℕ := 261173060

set_option maxRecDepth 100000 in
theorem P1_prime : Nat.Prime P1 := by norm_num [P1]

set_option maxRecDepth 100000 in
theorem P2_prime : Nat.Prime P2 := by norm_num [P2]

instance : Fact (Nat.Prime P1) := ⟨P1_prime⟩
instance : Fact (Nat.Prime P2) := ⟨P2_prime⟩

lemma pow_cast_eq {P : ℕ} (g e : ℕ) : (g : ZMod P) ^ e = ((g ^ e % P : ℕ) : ZMod P) := by
  rw [ZMod.natCast_mod]; push_cast; rfl

lemma one_of_nat {P : ℕ} [Fact (1 < P)] {m : ℕ} (h : ((m % P : ℕ) : ZMod P) = 1) : m % P = 1 := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, Nat.mod_mod, ZMod.val_one] at this

theorem g1_125 : (g1 : ZMod P1) ^ 125 = 1 := by
  rw [pow_cast_eq, show g1 ^ 125 % P1 = 1 by decide]; simp

theorem g2_125 : (g2 : ZMod P2) ^ 125 = 1 := by
  rw [pow_cast_eq, show g2 ^ 125 % P2 = 1 by decide]; simp

instance : Fact (1 < P1) := ⟨by decide⟩
instance : Fact (1 < P2) := ⟨by decide⟩

theorem g1_25 : (g1 : ZMod P1) ^ 25 ≠ 1 := by
  rw [pow_cast_eq]; intro h; have := one_of_nat h; revert this; decide

theorem g2_25 : (g2 : ZMod P2) ^ 25 ≠ 1 := by
  rw [pow_cast_eq]; intro h; have := one_of_nat h; revert this; decide

/-! ## Arrays of vectors and `firstNZ` -/

/-- The values of `v` as an array of 9 naturals `< 125`. -/
def arrOf (v : Fin 9 → ZMod 125) : Array ℕ := tab 9 (fun j => if h : j < 9 then (v ⟨j, h⟩).val else 0)

lemma arrOf_getD (v : Fin 9 → ZMod 125) (j : Fin 9) : (arrOf v).getD j 0 = (v j).val := by
  rw [arrOf, tab_getD _ j.2, dif_pos j.2]

lemma firstNZ_eq (u : Array ℕ) (i : ℕ) (hi : i < 9) (h0 : ∀ j < i, u.getD j 0 % 5 = 0)
    (h1 : u.getD i 0 % 5 ≠ 0) : firstNZ u = i := by
  have : (List.range 9).find? (fun j => u.getD j 0 % 5 != 0) = some i := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simpa using h1, i, by simpa using hi, List.getElem_range _, fun j hj => ?_⟩
    rw [List.getElem_range]
    show (!(u.getD j 0 % 5 != 0)) = true
    rw [h0 j hj]; rfl
  rw [firstNZ, this]; rfl

lemma firstNZ_congr (u w : Array ℕ) (h : ∀ j < 9, u.getD j 0 % 5 = w.getD j 0 % 5) : firstNZ u = firstNZ w := by
  unfold firstNZ
  congr 1
  exact List.find?_congr (fun j hj => by rw [h j (List.mem_range.1 hj)])

lemma keyL3 (x : ℕ) : keyL 3 x = (x % 5) * 25 + (x / 5 % 5) * 5 + x / 25 % 5 := by
  simp only [keyL, dig]; norm_num; ring

lemma key_eq_one_all : ∀ x < 125, keyL 3 x ≤ 25 → x % 5 ≠ 0 → x = 1 := by decide

lemma key_eq_one {x : ℕ} (h : x < 125) (hk : keyL 3 x ≤ 25) (h5 : x % 5 ≠ 0) : x = 1 :=
  key_eq_one_all x h hk h5

/-! ## The reduction -/

/-- A canonical vector (level 3). -/
def Canon (v : Fin 9 → ZMod 125) : Prop := canonL 3 (arrOf v) = true

/-- The zeros forced by equidistribution, in both fields. -/
def Zer (n : ℕ) (v : Fin 9 → ZMod 125) : Prop :=
  ∀ e : ZMod 125, e ≠ 0 → Tsp (g1 : ZMod P1) n (e • v) = 0 ∧ Tsp (g2 : ZMod P2) n (e • v) = 0

lemma permB_smul (σ : Equiv.Perm (Fin 5)) (c : ZMod 125) (v : Fin 9 → ZMod 125) :
    permB σ (c • v) = c • permB σ v := by
  funext j
  unfold permB
  refine Fin.addCases (m := 4) (n := 5) (fun j => ?_) (fun r => ?_) j <;> simp [Fin.append_left, Fin.append_right]

lemma isUnit_of_val {x : ZMod 125} (h : x.val % 5 ≠ 0) : IsUnit x := by
  have h5 : Nat.Coprime x.val 5 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_five]; omega
  have hc := Nat.Coprime.pow_right 3 h5
  norm_num at hc
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_iff_coprime _ _).2 hc

lemma val_mul_dvd5 (a b : ZMod 125) (h : b.val % 5 = 0) : (a * b).val % 5 = 0 := by
  have : (a.val * b.val) % 5 = 0 := by rw [Nat.mul_mod, h, mul_zero, Nat.zero_mod]
  rw [ZMod.val_mul]; omega

lemma Zer_smul {n : ℕ} {v : Fin 9 → ZMod 125} (hZ : Zer n v) {u : ZMod 125} (hu : IsUnit u) : Zer n (u • v) := by
  intro e he
  rw [smul_smul]
  refine hZ (e * u) (fun h0 => he ?_)
  obtain ⟨w, rfl⟩ := hu
  have := congrArg (· * (w⁻¹ : (ZMod 125)ˣ).val) h0
  simpa [mul_assoc] using this

lemma Zer_perm {n : ℕ} {v : Fin 9 → ZMod 125} (hZ : Zer n v) (σ : Equiv.Perm (Fin 5)) : Zer n (permB σ v) := by
  intro e he
  rw [← permB_smul, Tsp_perm, Tsp_perm]
  exact hZ e he

lemma smul_zero_of_dvd5 (v : Fin 9 → ZMod 125) (h : ∀ j, (v j).val % 5 = 0) : (25 : ZMod 125) • v = 0 := by
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← ZMod.natCast_zmod_val (v j)]
  obtain ⟨q, hq⟩ : 5 ∣ (v j).val := Nat.dvd_of_mod_eq_zero (h j)
  rw [hq]; push_cast
  rw [show (25 : ZMod 125) * (5 * (q : ZMod 125)) = (125 : ZMod 125) * q by ring,
    show (125 : ZMod 125) = 0 by decide, zero_mul]

/-- The sorted vector: `b`-coordinates of `v₁` sorted by the key of their values. -/
noncomputable def sortB (v₁ : Fin 9 → ZMod 125) : Equiv.Perm (Fin 5) :=
  Tuple.sort (fun r => keyL 3 (v₁ (Fin.natAdd 4 r)).val)

lemma sortB_mono (v₁ : Fin 9 → ZMod 125) {r s : Fin 5} (h : r ≤ s) :
    keyL 3 (permB (sortB v₁) v₁ (Fin.natAdd 4 r)).val ≤ keyL 3 (permB (sortB v₁) v₁ (Fin.natAdd 4 s)).val := by
  have := Tuple.monotone_sort (fun r => keyL 3 (v₁ (Fin.natAdd 4 r)).val) h
  simpa [permB, sortB] using this

lemma sorted_permB (v₁ : Fin 9 → ZMod 125) :
    sortedB 3 (fun r => (arrOf (permB (sortB v₁) v₁)).getD (4 + r) 0) = true := by
  have key : ∀ k (hk : k < 5), (arrOf (permB (sortB v₁) v₁)).getD (4 + k) 0 =
      (permB (sortB v₁) v₁ (Fin.natAdd 4 ⟨k, hk⟩)).val := fun k hk => arrOf_getD _ (Fin.natAdd 4 ⟨k, hk⟩)
  have h01 := sortB_mono v₁ (show (0 : Fin 5) ≤ 1 by decide)
  have h12 := sortB_mono v₁ (show (1 : Fin 5) ≤ 2 by decide)
  have h23 := sortB_mono v₁ (show (2 : Fin 5) ≤ 3 by decide)
  have h34 := sortB_mono v₁ (show (3 : Fin 5) ≤ 4 by decide)
  have e0 := key 0 (by norm_num); have e1 := key 1 (by norm_num); have e2 := key 2 (by norm_num)
  have e3 := key 3 (by norm_num); have e4 := key 4 (by norm_num)
  simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [e0, e1]; exact h01
  · rw [e1, e2]; exact h12
  · rw [e2, e3]; exact h23
  · rw [e3, e4]; exact h34

/-- **Reduction to canonical vectors.** -/
theorem reduce (n : ℕ) (v : Fin 9 → ZMod 125) (hZ : Zer n v) (h0 : Tsp (g1 : ZMod P1) n 0 ≠ 0) :
    ∃ v', Canon v' ∧ Zer n v' := by
  classical
  by_cases hall : ∀ j, (v j).val % 5 = 0
  · exfalso
    have := (hZ 25 (by decide)).1
    rw [smul_zero_of_dvd5 v hall] at this
    exact h0 this
  push Not at hall
  set S := univ.filter (fun j : Fin 9 => (v j).val % 5 ≠ 0) with hS
  have hne : S.Nonempty := by obtain ⟨j, hj⟩ := hall; exact ⟨j, by simp [hS, hj]⟩
  set i := S.min' hne with hi
  have hiS : (v i).val % 5 ≠ 0 := by have := S.min'_mem hne; simp [hS] at this; exact this
  have hlt : ∀ j : Fin 9, j < i → (v j).val % 5 = 0 := by
    intro j hj
    by_contra hc
    have : i ≤ j := S.min'_le j (by simp [hS, hc])
    exact absurd hj (not_lt.2 this)
  have hu := isUnit_of_val hiS
  set u := (v i)⁻¹ with huv
  have huu : IsUnit u := ⟨⟨u, v i, ZMod.inv_mul_of_unit _ hu, ZMod.mul_inv_of_unit _ hu⟩, rfl⟩
  have hv1 : (1 : ZMod 125).val = 1 := rfl
  set v₁ := u • v with hv₁
  have hv₁i : v₁ i = 1 := by simp [hv₁, huv, ZMod.inv_mul_of_unit _ hu]
  have hv₁lt : ∀ j : Fin 9, j < i → (v₁ j).val % 5 = 0 := fun j hj => val_mul_dvd5 _ _ (hlt j hj)
  set σ := sortB v₁
  set v' := permB σ v₁ with hv'
  refine ⟨v', ?_, Zer_perm (Zer_smul hZ huu) σ⟩
  have hsort := sorted_permB v₁
  have hv'a : ∀ j : Fin 4, v' (Fin.castAdd 5 j) = v₁ (Fin.castAdd 5 j) := fun j => by simp [hv', permB]
  have hv'b : ∀ r : Fin 5, v' (Fin.natAdd 4 r) = v₁ (Fin.natAdd 4 (σ r)) := fun r => by simp [hv', permB]
  unfold Canon canonL
  rw [hsort, Bool.true_and]
  -- the first coordinate `≢ 0 (mod 5)` of `v'` and its value
  obtain ⟨i', hi'9, hfirst, hval⟩ : ∃ i' < 9, firstNZ (arrOf v') = i' ∧ (arrOf v').getD i' 0 = 1 := by
    by_cases ha : i.val < 4
    · refine ⟨i.val, i.2, firstNZ_eq _ _ i.2 (fun j hj => ?_) ?_, ?_⟩
      · have hj9 : j < 9 := by omega
        rw [arrOf_getD v' ⟨j, hj9⟩, show (⟨j, hj9⟩ : Fin 9) = Fin.castAdd 5 ⟨j, by omega⟩ from rfl, hv'a]
        exact hv₁lt _ (by show j < i.val; exact hj)
      · rw [arrOf_getD v' i, show i = Fin.castAdd 5 ⟨i.val, ha⟩ from rfl, hv'a,
          show (Fin.castAdd 5 ⟨i.val, ha⟩ : Fin 9) = i from rfl, hv₁i]; decide
      · rw [arrOf_getD v' i, show i = Fin.castAdd 5 ⟨i.val, ha⟩ from rfl, hv'a,
          show (Fin.castAdd 5 ⟨i.val, ha⟩ : Fin 9) = i from rfl, hv₁i]; decide
    · push Not at ha
      set r₁ : Fin 5 := σ.symm ⟨i.val - 4, by omega⟩ with hr₁
      have hb1 : v' (Fin.natAdd 4 r₁) = 1 := by
        rw [hv'b, hr₁, Equiv.apply_symm_apply]
        convert hv₁i using 2
        ext; simp; omega
      set T := univ.filter (fun r : Fin 5 => (v' (Fin.natAdd 4 r)).val % 5 ≠ 0) with hT
      have hTne : T.Nonempty := ⟨r₁, by simp [hT, hb1, hv1]⟩
      set s := T.min' hTne with hs
      have hsT : (v' (Fin.natAdd 4 s)).val % 5 ≠ 0 := by have := T.min'_mem hTne; simp [hT] at this; exact this
      have hsle : s ≤ r₁ := T.min'_le r₁ (by simp [hT, hb1, hv1])
      have hslt : ∀ r : Fin 5, r < s → (v' (Fin.natAdd 4 r)).val % 5 = 0 := by
        intro r hr
        by_contra hc
        exact absurd hr (not_lt.2 (T.min'_le r (by simp [hT, hc])))
      have hk : keyL 3 (v' (Fin.natAdd 4 s)).val ≤ 25 := by
        have := sortB_mono v₁ hsle
        rw [← hv'] at this
        rw [hb1] at this
        simpa [keyL, dig, hv1] using this
      have hs1 : (v' (Fin.natAdd 4 s)).val = 1 := key_eq_one (ZMod.val_lt _) hk hsT
      have hs5 := s.isLt
      refine ⟨4 + s.val, by omega, firstNZ_eq _ _ (by omega) (fun j hj => ?_) ?_, ?_⟩
      · by_cases hj4 : j < 4
        · rw [arrOf_getD v' ⟨j, by omega⟩, show (⟨j, by omega⟩ : Fin 9) = Fin.castAdd 5 ⟨j, hj4⟩ from rfl, hv'a]
          exact hv₁lt ⟨j, by omega⟩ (by show j < i.val; omega)
        · have hj9 : j < 9 := by omega
          have hj5 : j - 4 < 5 := by omega
          have e : (⟨j, hj9⟩ : Fin 9) = Fin.natAdd 4 ⟨j - 4, hj5⟩ := by
            ext; simp only [Fin.coe_natAdd]; omega
          rw [arrOf_getD v' ⟨j, hj9⟩, e]
          exact hslt ⟨j - 4, hj5⟩ (by show j - 4 < s.val; omega)
      · rw [arrOf_getD v' ⟨4 + s.val, by omega⟩, show (⟨4 + s.val, by omega⟩ : Fin 9) = Fin.natAdd 4 s from rfl, hs1]
        decide
      · rw [arrOf_getD v' ⟨4 + s.val, by omega⟩, show (⟨4 + s.val, by omega⟩ : Fin 9) = Fin.natAdd 4 s from rfl, hs1]
  rw [hfirst, hval]
  simp [hi'9]

end GT
