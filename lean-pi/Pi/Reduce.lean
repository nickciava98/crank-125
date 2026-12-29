import Pi.Theta
/-! # Theorem Π: from the finite check on `D` to every `y ∈ ℤ⁴`, and the identities

`H f` is invariant under `G` and under `y ↦ y + 80 w` (for the weights here, all `80ℤ⁴`-periodic), and every
`y` is carried into `D = {0 ≤ a ≤ b ≤ c ≤ 40, 0 ≤ d ≤ 40}` by sign changes, shifts and transpositions. -/
namespace Pi

/-! ## Periodicity -/

theorem emod20_shift (t u : ℤ) : (t + 80 * u) % 20 = t % 20 := by omega

theorem delta_shift (r : ℕ) (isH : Bool) (y w : V) : delta r isH (shift y w) = delta r isH y := by
  simp only [delta, phiL, phiR, shift, emod20_shift]

theorem ind_congr {a y a' y' : V}
    (h : ((y.a - a.a) % 20 = 0 ∧ (y.b - a.b) % 20 = 0 ∧ (y.c - a.c) % 20 = 0 ∧ (y.d - a.d) % 20 = 0 ∧
      (y.a - a.a + (y.b - a.b) + (y.c - a.c) + (y.d - a.d)) % 80 = 0) ↔
      ((y'.a - a'.a) % 20 = 0 ∧ (y'.b - a'.b) % 20 = 0 ∧ (y'.c - a'.c) % 20 = 0 ∧ (y'.d - a'.d) % 20 = 0 ∧
      (y'.a - a'.a + (y'.b - a'.b) + (y'.c - a'.c) + (y'.d - a'.d)) % 80 = 0)) :
    ind a y = ind a' y' := by
  rcases ind_values a y with h0 | h1 <;> rcases ind_values a' y' with h0' | h1'
  · rw [h0, h0']
  · have := ind_eq_of (h.2 (ind_ne_zero (a := a') (y := y') (by rw [h1']; norm_num)))
    omega
  · have := ind_eq_of (h.1 (ind_ne_zero (a := a) (y := y) (by rw [h1]; norm_num)))
    omega
  · rw [h1, h1']

theorem ind_shift (a y w : V) : ind a (shift y w) = ind a y := by
  apply ind_congr
  simp only [shift]
  omega

theorem R_shift (rels : List (V × ℤ)) (y w : V) : R rels (shift y w) = R rels y := by
  simp only [R, rel1, ind_shift]

theorem sg_add (s : Bool) (t u : ℤ) : sg s (t + 80 * u) = sg s t + 80 * sg s u := by
  cases s <;> simp [sg] <;> ring

theorem get_shift (y w : V) (i : Fin 3) : get (shift y w) i = get y i + 80 * get w i := by
  fin_cases i <;> rfl

theorem act_shift (g : SP) (y w : V) : act g (shift y w) = shift (act g y) (act g w) := by
  have e : act g (shift y w) = ⟨sg g.s0 (get (shift y w) g.p0), sg g.s1 (get (shift y w) g.p1),
      sg g.s2 (get (shift y w) g.p2), sg g.s3 (shift y w).d⟩ := rfl
  rw [e, get_shift, get_shift, get_shift]
  simp only [sg_add, act, shift]

theorem H_shift (f : V → ℤ) (hf : ∀ y w, f (shift y w) = f y) (y w : V) : H f (shift y w) = H f y := by
  simp only [H, act_shift, hf]

/-! ## Invariance under the moves -/

def flip0 : SP := ⟨0, 1, 2, true, false, false, false⟩
def flip1 : SP := ⟨0, 1, 2, false, true, false, false⟩
def flip2 : SP := ⟨0, 1, 2, false, false, true, false⟩
def flip3 : SP := ⟨0, 1, 2, false, false, false, true⟩
def swap01 : SP := ⟨1, 0, 2, false, false, false, false⟩
def swap12 : SP := ⟨0, 2, 1, false, false, false, false⟩

def moves : List SP := [flip0, flip1, flip2, flip3, swap01, swap12]

theorem moves_perm : ∀ h ∈ moves, (G.map fun g => comp g h).isPerm G = true := by
  decide

theorem H_move (f : V → ℤ) {h : SP} (hh : h ∈ moves) (y : V) : H f (act h y) = H f y := by
  have hp : (G.map fun g => comp g h).Perm G := List.isPerm_iff.1 (moves_perm h hh)
  unfold H
  have : (G.map fun g => f (act g (act h y))) = (G.map fun g => comp g h).map (fun g => f (act g y)) := by
    simp [List.map_map, Function.comp_def, act_comp]
  rw [this]
  exact (hp.map _).sum_eq

/-! ## Reaching `D` -/

def inD (z : V) : Prop := 0 ≤ z.a ∧ z.a ≤ z.b ∧ z.b ≤ z.c ∧ z.c ≤ 40 ∧ 0 ≤ z.d ∧ z.d ≤ 40

theorem reach (F : V → ℤ) (hS : ∀ y w, F (shift y w) = F y) (hM : ∀ h ∈ moves, ∀ y, F (act h y) = F y)
    (y : V) : ∃ z, inD z ∧ F y = F z := by
  -- signs and shifts: every coordinate into [0, 40]
  have step : ∀ y : V, ∃ y' : V, F y = F y' ∧ 0 ≤ y'.a ∧ y'.a ≤ 40 ∧ 0 ≤ y'.b ∧ y'.b ≤ 40 ∧
      0 ≤ y'.c ∧ y'.c ≤ 40 ∧ 0 ≤ y'.d ∧ y'.d ≤ 40 := by
    intro y
    -- coordinate a
    obtain ⟨y1, h1, ha1, ha2, hb1, hc1, hd1⟩ : ∃ y1 : V, F y = F y1 ∧ 0 ≤ y1.a ∧ y1.a ≤ 40 ∧
        y1.b = y.b ∧ y1.c = y.c ∧ y1.d = y.d := by
      by_cases ht : y.a % 80 ≤ 40
      · refine ⟨shift y ⟨-(y.a / 80), 0, 0, 0⟩, (hS _ _).symm, ?_⟩
        simp only [shift]; omega
      · refine ⟨shift (act flip0 y) ⟨y.a / 80 + 1, 0, 0, 0⟩, ?_, ?_⟩
        · rw [hS, hM flip0 (by simp [moves])]
        · simp only [shift, act, flip0, get, sg, Bool.false_eq_true, ↓reduceIte]; omega
    obtain ⟨y2, h2, hb2, hb3, ha3, hc2, hd2⟩ : ∃ y2 : V, F y1 = F y2 ∧ 0 ≤ y2.b ∧ y2.b ≤ 40 ∧
        y2.a = y1.a ∧ y2.c = y1.c ∧ y2.d = y1.d := by
      by_cases ht : y1.b % 80 ≤ 40
      · refine ⟨shift y1 ⟨0, -(y1.b / 80), 0, 0⟩, (hS _ _).symm, ?_⟩
        simp only [shift]; omega
      · refine ⟨shift (act flip1 y1) ⟨0, y1.b / 80 + 1, 0, 0⟩, ?_, ?_⟩
        · rw [hS, hM flip1 (by simp [moves])]
        · simp only [shift, act, flip1, get, sg, Bool.false_eq_true, ↓reduceIte]; omega
    obtain ⟨y3, h3, hc3, hc4, ha4, hb4, hd3⟩ : ∃ y3 : V, F y2 = F y3 ∧ 0 ≤ y3.c ∧ y3.c ≤ 40 ∧
        y3.a = y2.a ∧ y3.b = y2.b ∧ y3.d = y2.d := by
      by_cases ht : y2.c % 80 ≤ 40
      · refine ⟨shift y2 ⟨0, 0, -(y2.c / 80), 0⟩, (hS _ _).symm, ?_⟩
        simp only [shift]; omega
      · refine ⟨shift (act flip2 y2) ⟨0, 0, y2.c / 80 + 1, 0⟩, ?_, ?_⟩
        · rw [hS, hM flip2 (by simp [moves])]
        · simp only [shift, act, flip2, get, sg, Bool.false_eq_true, ↓reduceIte]; omega
    obtain ⟨y4, h4, hd4, hd5, ha5, hb5, hc5⟩ : ∃ y4 : V, F y3 = F y4 ∧ 0 ≤ y4.d ∧ y4.d ≤ 40 ∧
        y4.a = y3.a ∧ y4.b = y3.b ∧ y4.c = y3.c := by
      by_cases ht : y3.d % 80 ≤ 40
      · refine ⟨shift y3 ⟨0, 0, 0, -(y3.d / 80)⟩, (hS _ _).symm, ?_⟩
        simp only [shift]; omega
      · refine ⟨shift (act flip3 y3) ⟨0, 0, 0, y3.d / 80 + 1⟩, ?_, ?_⟩
        · rw [hS, hM flip3 (by simp [moves])]
        · simp only [shift, act, flip3, get, sg, Bool.false_eq_true, ↓reduceIte]; omega
    exact ⟨y4, h1.trans (h2.trans (h3.trans h4)), by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega⟩
  obtain ⟨y', hy', ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1⟩ := step y
  -- bubble sort of the first three coordinates
  have s01 : ∀ z : V, F z = F (act swap01 z) := fun z => (hM swap01 (by simp [moves]) z).symm
  have s12 : ∀ z : V, F z = F (act swap12 z) := fun z => (hM swap12 (by simp [moves]) z).symm
  -- after `sort2` the first two are ordered
  obtain ⟨u, hu, hu1, hu2, hu3⟩ : ∃ u : V, F y' = F u ∧ u.a ≤ u.b ∧ u.d = y'.d ∧
      ((u.a = y'.a ∧ u.b = y'.b ∧ u.c = y'.c) ∨ (u.a = y'.b ∧ u.b = y'.a ∧ u.c = y'.c)) := by
    by_cases h : y'.a ≤ y'.b
    · exact ⟨y', rfl, h, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · refine ⟨act swap01 y', s01 y', ?_, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
      simp only [act, swap01, get, sg, Bool.false_eq_true, ↓reduceIte]; omega
  obtain ⟨u2, hu2', hv1, hv2, hv3⟩ : ∃ u2 : V, F u = F u2 ∧ u2.b ≤ u2.c ∧ u2.d = u.d ∧
      ((u2.a = u.a ∧ u2.b = u.b ∧ u2.c = u.c) ∨ (u2.a = u.a ∧ u2.b = u.c ∧ u2.c = u.b)) := by
    by_cases h : u.b ≤ u.c
    · exact ⟨u, rfl, h, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · refine ⟨act swap12 u, s12 u, ?_, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
      simp only [act, swap12, get, sg, Bool.false_eq_true, ↓reduceIte]; omega
  obtain ⟨z, hz, hz1, hz2, hz3⟩ : ∃ z : V, F u2 = F z ∧ z.a ≤ z.b ∧ z.d = u2.d ∧
      ((z.a = u2.a ∧ z.b = u2.b ∧ z.c = u2.c) ∨ (z.a = u2.b ∧ z.b = u2.a ∧ z.c = u2.c)) := by
    by_cases h : u2.a ≤ u2.b
    · exact ⟨u2, rfl, h, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · refine ⟨act swap01 u2, s01 u2, ?_, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
      simp only [act, swap01, get, sg, Bool.false_eq_true, ↓reduceIte]; omega
  refine ⟨z, ?_, hy'.trans (hu.trans (hu2'.trans hz))⟩
  unfold inD
  rcases hu3 with ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩ <;> rcases hv3 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
    rcases hz3 with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩ <;> omega

/-! ## The finite check gives the equality everywhere -/

theorem checkD_spec {f₁ f₂ : V → ℤ} (h : checkD f₁ f₂ = true) {z : V} (hz : inD z) : H f₁ z = H f₂ z := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hz
  simp only [checkD, List.all_eq_true, List.mem_range] at h
  have := h z.a.toNat (by omega) z.b.toNat (by omega) z.c.toNat (by omega) z.d.toNat (by omega)
  have hz' : (⟨(z.a.toNat : ℤ), (z.b.toNat : ℤ), (z.c.toNat : ℤ), (z.d.toNat : ℤ)⟩ : V) = z := by
    ext <;> simp <;> omega
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega), hz'] at this
  simpa using this

theorem H_eq_of_checkD {f₁ f₂ : V → ℤ} (hf₁ : ∀ y w, f₁ (shift y w) = f₁ y)
    (hf₂ : ∀ y w, f₂ (shift y w) = f₂ y) (h : checkD f₁ f₂ = true) (y : V) : H f₁ y = H f₂ y := by
  obtain ⟨z, hz, e⟩ := reach (fun y => H f₁ y - H f₂ y)
    (fun y w => by simp only [H_shift f₁ hf₁, H_shift f₂ hf₂])
    (fun h hh y => by simp only [H_move f₁ hh, H_move f₂ hh]) y
  have := checkD_spec h hz
  omega

theorem G_length : G.length = 96 := by
  rfl

/-- **Theorem Π, lattice part.** A certificate that passes `certOK` gives `θ_N(δ) = 0` for every `N`. -/
theorem theta_delta_zero (r : ℕ) (isH : Bool) (rels : List (V × ℤ)) (h : certOK r isH rels = true) (N : ℤ) :
    theta N (delta r isH) = 0 := by
  simp only [certOK, Bool.and_eq_true] at h
  have hH : H (delta r isH) = H (R rels) :=
    funext (H_eq_of_checkD (delta_shift r isH) (R_shift rels) h.2)
  have e1 := theta_H N (delta r isH)
  have e2 := theta_H N (R rels)
  rw [hH] at e1
  rw [theta_R N rels h.1] at e2
  rw [G_length] at e1 e2
  omega

/-- The same, split into the two sides: `θ_N(φ_L) = ε θ_N(φ_R)`. -/
theorem theta_phiL_eq (r : ℕ) (isH : Bool) (rels : List (V × ℤ)) (h : certOK r isH rels = true) (N : ℤ) :
    theta N (phiL r (classes r isH).1 (classes r isH).2.1) =
      (classes r isH).2.2 * theta N (phiR r isH) := by
  have h0 := theta_delta_zero r isH rels h N
  have : delta r isH = fun y => phiL r (classes r isH).1 (classes r isH).2.1 y -
      (classes r isH).2.2 * phiR r isH y := by
    funext y; simp only [delta]
  rw [this, theta_sub, theta_smul] at h0
  omega

end Pi
