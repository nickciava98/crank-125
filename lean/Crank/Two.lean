import Crank.Models
/-! Le celle a due blocchi sono valide (classi C0, C1, D). -/
namespace Crank

theorem forall₂_FG {R : List ℕ → List ℕ → Prop} (F G : List ℕ × List ℕ → List ℕ)
    (h : ∀ fg ∈ FG, R (F fg) (G fg)) : List.Forall₂ R (FG.map F) (FG.map G) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr h

theorem fill_word {f : List ℕ} (h : f ∈ fills) : IsWord f := ((fill_mem f).mp h).1
theorem fill_sum {f : List ℕ} (h : f ∈ fills) : f.sum = 4 := ((fill_mem f).mp h).2

theorem valid_two (k L R : ℕ) (P M Q : List ℕ) (hP : IsPre L P) (hQ : IsSuf (k - R) Q) (hMw : IsWord M)
    (hMs : M.sum = 5 * (R - L) - 4) (hLR : L < R) (hRk : R ≤ k)
    (C : List (List ℕ × List ℕ)) (hC : C.map Prod.snd = FG.map (fun fg => P ++ (fg.1 ++ M ++ fg.2) ++ Q))
    (hlen : C.length = 25) : valid C = true := by
  set Xs := FG.map (fun fg => fg.1 ++ M ++ fg.2) with hXs
  have hC' : C.map Prod.snd = Xs.map (fun X => P ++ X ++ Q) := by rw [hC, hXs, List.map_map]; rfl
  have hXw : ∀ X ∈ Xs, IsWord X := by
    intro X hX
    obtain ⟨fg, hfg, rfl⟩ := List.mem_map.mp hX
    obtain ⟨h1, h2⟩ := fg_mem hfg
    exact isWord_append.mpr ⟨isWord_append.mpr ⟨fill_word h1, hMw⟩, fill_word h2⟩
  have hsum : ∀ X ∈ Xs, (P ++ X ++ Q).sum % 5 = 4 := by
    intro X hX
    obtain ⟨fg, hfg, rfl⟩ := List.mem_map.mp hX
    obtain ⟨h1, h2⟩ := fg_mem hfg
    simp only [List.sum_append, isPre_sum L P hP, fill_sum h1, fill_sum h2, hMs, isSuf_sum _ Q hQ]
    omega
  have hlen' : C.length = 5 * 5 := hlen
  have hx := ctxOf_mem L (k - R) P Q hP hQ
  obtain ⟨y, us, hM⟩ := runs_cons_eq M
  have hMsum := runs_sum M hMw
  rw [hM] at hMsum
  rcases us with _ | ⟨t, _ | ⟨u2, us⟩⟩
  · -- C0
    have hy : y % 5 = 1 := by simp at hMsum; omega
    have h := valid_PXQ L (k - R) P Q hP hQ C Xs hC' hXw hsum 5 hlen' (msC0.map (evR ![y])) 0
      (fun _ _ _ => by
        rw [msC0, ms_FG, List.map_map, hXs]
        apply forall₂_FG
        intro fg _
        simp only [Function.comp_apply, runs_C0 fg.1 M fg.2 y hM, add_zero, and_self])
    rcases h with h | ⟨_, _, _, h⟩
    · exact h
    · rw [h]; exact certC0 _ hx ![y] hy
  · -- C1
    have hy : (y + t + 2) % 5 = 1 := by simp at hMsum; omega
    have h := valid_PXQ L (k - R) P Q hP hQ C Xs hC' hXw hsum 5 hlen' (msC1.map (evR ![y, t])) 0
      (fun _ _ _ => by
        rw [msC1, ms_FG, List.map_map, hXs]
        apply forall₂_FG
        intro fg _
        simp only [Function.comp_apply, runs_C1 fg.1 M fg.2 y t hM, add_zero, and_self])
    rcases h with h | ⟨_, _, _, h⟩
    · exact h
    · rw [h]; exact certC1 _ hx ![y, t] hy
  · -- D
    set us' := t :: u2 :: us with hus'
    set I := us'.dropLast with hI
    set x := us'.getLast (by simp [hus']) with hxdef
    have hsplit : us' = I ++ [x] := (List.dropLast_append_getLast _).symm
    have hIne : I ≠ [] := by simp [hI, hus']
    set u := I.head hIne
    set x' := I.getLast hIne
    have hu : I.head? = some u := List.head?_eq_some_head hIne
    have hv : I.getLast? = some x' := List.getLast?_eq_some_getLast hIne
    have hM' : runs M = y :: (I ++ [x]) := by rw [hM, ← hsplit]
    have hA : ∀ f : List ℕ, (runs f).dropLast ++ [(runs f).getLastD 0 + y] ≠ [] := by intro f; simp
    -- una parola ordinata della cella rende `I` una catena
    have hIc : (∃ X ∈ Xs, (rhoP P ++ runs X ++ rhoQ Q).tail.IsChain (· ≤ ·)) → I.IsChain (· ≤ ·) := by
      rintro ⟨X, hX, hc⟩
      obtain ⟨fg, _, rfl⟩ := List.mem_map.mp hX
      rw [runs_Dreal fg.1 M fg.2 y x I hM'] at hc
      have e : rhoP P ++ (((runs fg.1).dropLast ++ [(runs fg.1).getLastD 0 + y]) ++ I ++
          ([x + (runs fg.2).headD 0] ++ (runs fg.2).tail)) ++ rhoQ Q =
          (rhoP P ++ ((runs fg.1).dropLast ++ [(runs fg.1).getLastD 0 + y])) ++ I ++
          ([x + (runs fg.2).headD 0] ++ (runs fg.2).tail ++ rhoQ Q) := by simp
      rw [e, List.append_assoc, tail_append_of_ne (by simp)] at hc
      exact hc.infix (List.infix_append' _ _ _)
    have h := valid_PXQ L (k - R) P Q hP hQ C Xs hC' hXw hsum 5 hlen' (msD.map (evR ![y, u, x', x]))
      (2 - (I.length : ℤ))
      (fun _ _ hex => by
        have hc := hIc hex
        rw [msD, ms_FG, List.map_map, hXs]
        apply forall₂_FG
        intro fg _
        simp only [Function.comp_apply]
        rw [runs_Dreal fg.1 M fg.2 y x I hM', runs_Dmodel]
        exact ⟨mokB_collapse _ _ _ _ _ _ u x' (hA fg.1) hu hv hc,
          mval_collapse _ _ _ _ I u x' (hA fg.1) (by simp)⟩)
    rcases h with h | ⟨hcP, hcQ, ⟨X, hX, ho⟩, h⟩
    · exact h
    · rw [h]
      have hc := hIc ⟨X, hX, (chains_of_ordered L (k - R) P X Q hP hQ ho).2.2⟩
      exact certD _ hx ![y, u, x', x] (chain_le_last I hc u (List.mem_of_head? hu) x' hv)

end Crank
