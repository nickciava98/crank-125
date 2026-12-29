import Pi.GCanon
/-! # Theorem G, part 5: soundness of the certificate

A canonical vector `v` with `T(e • v) = 0` for every `e ≠ 0` gives, through the base-5 digits of its values, a
level-1 zero `x` (`T(25 v) = 0`) in `zeros1`, then a level-2 zero `z` (`T(5 v) = 0`) in `zeros2 x`, then a lift
`v = z + 25 t` checked by `check3`, which says `T(v) ≠ 0` in `F_{P₁}` or `F_{P₂}`. With the parts of the certificate
covering all level-1 zeros (`head`) this is a contradiction (`G_of_cert`). -/
namespace GT

open Finset GF

/-! ## Encodings and digits -/

def enc4 (f : ℕ → ℕ) : ℕ := f 0 + 5 * f 1 + 25 * f 2 + 125 * f 3

def enc5 (f : ℕ → ℕ) : ℕ := f 0 + 5 * f 1 + 25 * f 2 + 125 * f 3 + 625 * f 4

lemma enc4_lt (f : ℕ → ℕ) (hf : ∀ j, f j < 5) : enc4 f < 625 := by
  have := hf 0; have := hf 1; have := hf 2; have := hf 3; unfold enc4; omega

lemma enc5_lt (f : ℕ → ℕ) (hf : ∀ j, f j < 5) : enc5 f < 3125 := by
  have := hf 0; have := hf 1; have := hf 2; have := hf 3; have := hf 4; unfold enc5; omega

lemma dig_enc4 (f : ℕ → ℕ) (hf : ∀ j, f j < 5) (j : ℕ) (hj : j < 4) : dig (enc4 f) j = f j := by
  have := hf 0; have := hf 1; have := hf 2; have := hf 3
  interval_cases j <;> simp only [dig, enc4] <;> norm_num <;> omega

lemma dig_enc5 (f : ℕ → ℕ) (hf : ∀ j, f j < 5) (j : ℕ) (hj : j < 5) : dig (enc5 f) j = f j := by
  have := hf 0; have := hf 1; have := hf 2; have := hf 3; have := hf 4
  interval_cases j <;> simp only [dig, enc5] <;> norm_num <;> omega

/-- The digit vector of `(enc4 f, enc5 (f ∘ (4 + ·)))` is `f`. -/
lemma dv_enc (f : ℕ → ℕ) (hf : ∀ j, f j < 5) (j : ℕ) (hj : j < 9) :
    (dv (enc4 f) (enc5 (fun r => f (4 + r)))).getD j 0 = f j := by
  rw [dv, tab_getD _ hj]
  split_ifs with h
  · exact dig_enc4 f hf j h
  · rw [dig_enc5 _ (fun r => hf _) _ (by omega)]; congr 1; omega

lemma addv_enc (u : Array ℕ) (m : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 5) (j : ℕ) (hj : j < 9) :
    (addv u m (enc4 f) (enc5 (fun r => f (4 + r)))).getD j 0 = u.getD j 0 + m * f j := by
  rw [addv, tab_getD _ hj, dv_enc f hf j hj]

/-! ## Congruence of the checks -/

lemma sortedB_congr (L : ℕ) (b c : ℕ → ℕ) (h : ∀ r < 5, keyL L (b r) = keyL L (c r)) :
    sortedB L b = sortedB L c := by
  simp only [sortedB, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num)]

lemma keyL_succ_le (L a b : ℕ) (h : keyL (L + 1) a ≤ keyL (L + 1) b) : keyL L a ≤ keyL L b := by
  simp only [keyL, dig] at h
  have := Nat.mod_lt (a / 5 ^ L) (show 5 > 0 by norm_num)
  have := Nat.mod_lt (b / 5 ^ L) (show 5 > 0 by norm_num)
  omega

lemma sortedB_succ (L : ℕ) (b : ℕ → ℕ) (h : sortedB (L + 1) b = true) : sortedB L b = true := by
  simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨⟨keyL_succ_le _ _ _ h1, keyL_succ_le _ _ _ h2⟩, keyL_succ_le _ _ _ h3⟩, keyL_succ_le _ _ _ h4⟩

lemma keyL1_mod (x : ℕ) : keyL 1 (x % 5) = keyL 1 x := by simp [keyL, dig]

lemma keyL2_mod (x : ℕ) : keyL 2 (x % 25) = keyL 2 x := by
  simp only [keyL, dig]; norm_num; omega

/-! ## Membership in the lists of the checker -/

lemma mem_zerosOf (K : Ctx) (u : Array ℕ) (LA LB : List ℕ) (keep : ℕ → ℕ → Bool) (ta tb : ℕ) (ha : ta ∈ LA)
    (hb : tb ∈ LB) (h0 : dotW K (arowAt K u ta) (bcolAt K u tb) = 0) (hk : keep ta tb = true) :
    (ta, tb) ∈ zerosOf K u LA LB keep := by
  simp only [zerosOf, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  exact ⟨ta, ha, (tb, bcolAt K u tb), ⟨⟨tb, hb, rfl⟩, h0, hk⟩, rfl⟩

lemma mem_cover {α : Type*} (l : List α) (x : α) (hx : x ∈ l) (K S : ℕ) (hS : 0 < S) (hl : l.length ≤ K * S) :
    ∃ k < K, x ∈ (l.drop (k * S)).take S := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hk : i / S < K := by
    rw [Nat.div_lt_iff_lt_mul hS]; omega
  refine ⟨i / S, hk, ?_⟩
  have h1 : i % S < ((l.drop (i / S * S)).take S).length := by
    simp only [List.length_take, List.length_drop]
    have := Nat.mod_lt i hS
    have := Nat.div_add_mod' i S
    omega
  have h2 : ((l.drop (i / S * S)).take S)[i % S] = l[i] := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1
    exact Nat.div_add_mod' i S
  rw [← h2]
  exact List.getElem_mem h1

lemma zero_of_cast {P m : ℕ} (hP : 0 < P) (h : ((m % P : ℕ) : ZMod P) = 0) : m % P = 0 := by
  have : P ∣ m % P := (ZMod.natCast_eq_zero_iff _ _).1 h
  exact Nat.eq_zero_of_dvd_of_lt this (Nat.mod_lt _ hP)

lemma dotW_zero (n P g : ℕ) (hP : 0 < P) (hn : n ≤ 124) (hg : (g : ZMod P) ^ 125 = 1) (u : Array ℕ) (ta tb : ℕ)
    (h : Tsp (g : ZMod P) n (vecOf u ta tb) = 0) :
    dotW (mkCtx n P g) (arowAt (mkCtx n P g) u ta) (bcolAt (mkCtx n P g) u tb) = 0 := by
  have he := entry_eq g n hn hg u ta tb
  rw [h] at he
  unfold dotW at he ⊢
  exact zero_of_cast (P := P) hP he

lemma canon_of (L : ℕ) (y u : Array ℕ) (hsort : sortedB L (fun r => u.getD (4 + r) 0) = true)
    (hkey : ∀ r < 5, keyL L (y.getD (4 + r) 0) = keyL L (u.getD (4 + r) 0))
    (hnz : ∀ j < 9, y.getD j 0 % 5 = u.getD j 0 % 5) (hi : firstNZ u < 9)
    (hval : y.getD (firstNZ u) 0 % 5 ^ L = 1) : canonL L y = true := by
  unfold canonL
  rw [sortedB_congr L _ _ hkey, hsort, firstNZ_congr y u hnz, hval]
  simp [hi]

lemma enc_zero4 : enc4 (fun _ => 0) = 0 := by simp [enc4]

lemma enc_zero5 : enc5 (fun _ => 0) = 0 := by simp [enc5]

/-- **The checker refutes every canonical vector.** -/
theorem canon_contra (n : ℕ) (hn : n ≤ 124) (v : Fin 9 → ZMod 125) (hC : Canon v) (hZ : Zer n v)
    (hp : ∀ x ∈ zeros1 (mkCtx n P1 g1),
      (zeros2 (mkCtx n P1 g1) x).all (fun z => check3 (mkCtx n P1 g1) (mkCtx n P2 g2) z) = true) : False := by
  set K := mkCtx n P1 g1 with hK
  set K2 := mkCtx n P2 g2 with hK2
  unfold Canon canonL at hC
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
  set u := arrOf v with hu
  have hW : ∀ j < 9, u.getD j 0 < 125 := fun j hj => by
    rw [hu, show j = (⟨j, hj⟩ : Fin 9).val from rfl, arrOf_getD]; exact ZMod.val_lt _
  have hvW : ∀ j : Fin 9, v j = (u.getD j 0 : ZMod 125) := fun j => by
    rw [hu, arrOf_getD, ZMod.natCast_zmod_val]
  obtain ⟨hs3, hi9, hval⟩ := hC
  set i := firstNZ u with hi
  have hWi : u.getD i 0 = 1 := by
    have := hW i hi9; have h125 : u.getD i 0 % 125 = 1 := hval; omega
  -- digits
  set D0 : ℕ → ℕ := fun j => u.getD j 0 % 5 with hD0
  set D1 : ℕ → ℕ := fun j => u.getD j 0 / 5 % 5 with hD1
  set D2 : ℕ → ℕ := fun j => u.getD j 0 / 25 % 5 with hD2
  have hD0l : ∀ j, D0 j < 5 := fun j => Nat.mod_lt _ (by norm_num)
  have hD1l : ∀ j, D1 j < 5 := fun j => Nat.mod_lt _ (by norm_num)
  have hD2l : ∀ j, D2 j < 5 := fun j => Nat.mod_lt _ (by norm_num)
  set ta1 := enc4 D0; set tb1 := enc5 (fun r => D0 (4 + r))
  set ta2 := enc4 D1; set tb2 := enc5 (fun r => D1 (4 + r))
  set ta3 := enc4 D2; set tb3 := enc5 (fun r => D2 (4 + r))
  set x := dv ta1 tb1 with hx
  set z := addv x 5 ta2 tb2 with hz
  have hxj : ∀ j < 9, x.getD j 0 = u.getD j 0 % 5 := fun j hj => dv_enc D0 hD0l j hj
  have hzj : ∀ j < 9, z.getD j 0 = u.getD j 0 % 25 := fun j hj => by
    rw [hz, addv_enc x 5 D1 hD1l j hj, hxj j hj]; simp only [hD1]; omega
  have hvj : ∀ j < 9, (addv z 25 ta3 tb3).getD j 0 = u.getD j 0 := fun j hj => by
    rw [addv_enc z 25 D2 hD2l j hj, hzj j hj]; simp only [hD2]; have := hW j hj; omega
  have hs2 : sortedB 2 (fun r => u.getD (4 + r) 0) = true := sortedB_succ 2 _ hs3
  have hs1 : sortedB 1 (fun r => u.getD (4 + r) 0) = true := sortedB_succ 1 _ hs2
  have hdig1 : dig ta2 i = 0 ∨ ¬ i < 4 := by
    by_cases h4 : i < 4
    · left; rw [dig_enc4 D1 hD1l i h4]; simp only [hD1, hWi]
    · right; exact h4
  -- level 1
  have hx1 : x ∈ zeros1 K := by
    refine List.mem_map.2 ⟨(ta1, tb1), mem_zerosOf _ _ _ _ _ _ _ (List.mem_range.2 (enc4_lt _ hD0l))
      (List.mem_range.2 (enc5_lt _ (fun r => hD0l _))) ?_ ?_, rfl⟩
    · refine dotW_zero n P1 g1 (by decide) hn g1_125 _ _ _ ?_
      have hv : vecOf (tab 9 (fun _ => 0)) ta1 tb1 = (25 : ZMod 125) • v := by
        funext j
        rw [vecOf, addv_enc _ 25 D0 hD0l j j.2, tab_getD _ j.2, Pi.smul_apply, smul_eq_mul, hvW j]
        rw [show (25 : ZMod 125) * (u.getD j 0 : ZMod 125) = ((25 * u.getD j 0 : ℕ) : ZMod 125) by push_cast; ring]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by simp only [hD0]; omega)
      rw [hv]; exact (hZ 25 (by decide)).1
    · exact canon_of 1 _ u hs1 (fun r hr => by rw [hxj _ (by omega), keyL1_mod])
        (fun j hj => by rw [hxj j hj]; omega) hi9 (by rw [hxj _ hi9, hWi] <;> norm_num)
  -- level 2
  have hz2 : z ∈ zeros2 K x := by
    have hfx : firstNZ x = i := firstNZ_congr x u (fun j hj => by rw [hxj j hj]; omega)
    refine List.mem_map.2 ⟨(ta2, tb2), mem_zerosOf _ _ _ _ _ _ _ ?_ ?_ ?_ ?_, rfl⟩
    · simp only [liftsA, List.mem_filter, List.mem_range, hfx, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, beq_iff_eq]
      refine ⟨enc4_lt _ hD1l, ?_⟩
      rcases hdig1 with h | h
      · right; exact h
      · left; exact h
    · simp only [liftsB, List.mem_filter, List.mem_range, hfx, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
      refine ⟨enc5_lt _ (fun r => hD1l _), ?_, ?_⟩
      · by_cases h4 : 4 ≤ i
        · right; rw [dig_enc5 _ (fun r => hD1l _) _ (by omega), show 4 + (i - 4) = i by omega]
          simp only [hD1, hWi]
        · left; exact h4
      · rw [sortedB_congr 2 _ (fun r => u.getD (4 + r) 0) (fun r hr => by
          rw [hxj _ (by omega), dig_enc5 _ (fun r => hD1l _) _ hr]
          simp only [hD1]
          rw [← keyL2_mod (u.getD (4 + r) 0)]; congr 1; norm_num; omega)]
        exact hs2
    · refine dotW_zero n P1 g1 (by decide) hn g1_125 _ _ _ ?_
      have hv : vecOf (tab 9 (fun j => 5 * x.getD j 0)) ta2 tb2 = (5 : ZMod 125) • v := by
        funext j
        rw [vecOf, addv_enc _ 25 D1 hD1l j j.2, tab_getD _ j.2, hxj j j.2, Pi.smul_apply, smul_eq_mul, hvW j]
        rw [show (5 : ZMod 125) * (u.getD j 0 : ZMod 125) = ((5 * u.getD j 0 : ℕ) : ZMod 125) by push_cast; ring]
        simp only [hD1]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by have := hW j j.2; omega)
      rw [hv]; exact (hZ 5 (by decide)).1
    · have hk2 : ∀ r < 5, keyL 2 (z.getD (4 + r) 0) = keyL 2 (u.getD (4 + r) 0) := fun r hr => by
        rw [hzj _ (by omega), keyL2_mod]
      exact canon_of 2 _ u hs2 hk2 (fun j hj => by rw [hzj j hj]; omega) hi9 (by rw [hzj _ hi9, hWi] <;> norm_num)
  -- level 3
  have hc := List.all_eq_true.1 (hp x hx1) z hz2
  have hfz : firstNZ z = i := firstNZ_congr z u (fun j hj => by rw [hzj j hj]; omega)
  simp only [check3, List.all_eq_true, List.mem_map] at hc
  have hta3 : ta3 ∈ liftsA z := by
    simp only [liftsA, List.mem_filter, List.mem_range, hfz, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq]
    refine ⟨enc4_lt _ hD2l, ?_⟩
    by_cases h4 : i < 4
    · right; rw [dig_enc4 D2 hD2l i h4]; simp only [hD2, hWi]
    · left; exact h4
  have htb3 : tb3 ∈ liftsB 3 z := by
    simp only [liftsB, List.mem_filter, List.mem_range, hfz, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
    refine ⟨enc5_lt _ (fun r => hD2l _), ?_, ?_⟩
    · by_cases h4 : 4 ≤ i
      · right; rw [dig_enc5 _ (fun r => hD2l _) _ (by omega), show 4 + (i - 4) = i by omega]
        simp only [hD2, hWi]
      · left; exact h4
    · rw [sortedB_congr 3 _ (fun r => u.getD (4 + r) 0) (fun r hr => by
        rw [hzj _ (by omega), dig_enc5 _ (fun r => hD2l _) _ hr]
        simp only [hD2]
        congr 1; have := hW (4 + r) (by omega); rw [show 5 ^ (3 - 1) = 25 by norm_num]; omega)]
      exact hs3
  have hc3 := hc ta3 hta3 (tb3, bcolAt K z tb3) ⟨tb3, htb3, rfl⟩
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hc3
  have hvv : vecOf z ta3 tb3 = v := by
    funext j; rw [vecOf, hvj j j.2, hvW j]
  have hT1 : Tsp (g1 : ZMod P1) n v = 0 := by simpa using (hZ 1 (by decide)).1
  have hT2 : Tsp (g2 : ZMod P2) n v = 0 := by simpa using (hZ 1 (by decide)).2
  rcases hc3 with h | h
  · exact h (dotW_zero n P1 g1 (by decide) hn g1_125 z ta3 tb3 (by rw [hvv]; exact hT1))
  · apply h
    unfold single
    refine dotW_zero n P2 g2 (by decide) hn g2_125 _ _ _ ?_
    have hv' : vecOf (addv z 25 ta3 tb3) 0 0 = v := by
      funext j
      have e := addv_enc (addv z 25 ta3 tb3) 25 (fun _ => 0) (fun _ => by norm_num) j j.2
      rw [enc_zero4, enc_zero5] at e
      rw [vecOf, e, hvj j j.2, hvW j]; simp
    rw [hv']; exact hT2

/-- **Theorem G from its certificate.** -/
theorem G_of_cert (n : ℕ) (hn : n ≤ 124) (N K S : ℕ) (hS : 0 < S) (hh : head n P1 g1 = (N, true))
    (hNK : N ≤ K * S) (hp : ∀ k < K, part n P1 g1 P2 g2 S k = true) (v : Fin 9 → ZMod 125) (k : ZMod 125) :
    ¬ ∀ ρ : ZMod 125, 125 * Nat.card {μ : {μ : YoungDiagram // μ.card = n} // gstat v μ.1 + k = ρ} =
      Fintype.card n.Partition := by
  intro hE
  have hZ : Zer n v := fun e he =>
    ⟨Tsp_zero_of_equi g1_125 g1_25 n v k hE e he, Tsp_zero_of_equi g2_125 g2_25 n v k hE e he⟩
  simp only [head, Prod.mk.injEq, bne_iff_ne, ne_eq] at hh
  obtain ⟨hlen, hT0⟩ := hh
  have h0 : Tsp (g1 : ZMod P1) n 0 ≠ 0 := by
    intro h
    apply hT0
    unfold single
    refine dotW_zero n P1 g1 (by decide) hn g1_125 _ _ _ ?_
    have hv : vecOf (tab 9 (fun _ => 0)) 0 0 = 0 := by
      funext j
      have e := addv_enc (tab 9 (fun _ => 0)) 25 (fun _ => 0) (fun _ => by norm_num) j j.2
      rw [enc_zero4, enc_zero5] at e
      rw [vecOf, e, tab_getD _ j.2]; simp
    rw [hv]; exact h
  obtain ⟨v', hC, hZ'⟩ := reduce n v hZ h0
  refine canon_contra n hn v' hC hZ' (fun x hx => ?_)
  obtain ⟨k', hk', hmem⟩ := mem_cover _ x hx K S hS (by rw [hlen]; exact hNK)
  have := hp k' hk'
  simp only [part, List.all_eq_true] at this
  exact List.all_eq_true.2 (this x hmem)

end GT
