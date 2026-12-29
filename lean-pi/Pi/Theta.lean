import Mathlib
import PiFast.Defs
/-! # Theorem Π: theta coefficients of a weight on ℤ⁴ and their invariances

`theta N f = Σ_{Q y = N} f y`, the `N`-th coefficient of `Σ_y f(y) q^{Q(y)}`. It is invariant under the
96 signed permutations of `G` and, on the cosets `a + 20L`, under the reflection `refl`. -/
namespace Pi

open Finset

@[ext] theorem V.ext' {x y : V} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) (h4 : x.d = y.d) :
    x = y := by
  cases x; cases y; simp_all

def ofTuple (t : ℤ × ℤ × ℤ × ℤ) : V := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

/-- The integer points with `Q y = N`. -/
def sphere (N : ℤ) : Finset V :=
  ((Icc (-N) N ×ˢ Icc (-N) N ×ˢ Icc (-N) N ×ˢ Icc (-N) N).image ofTuple).filter (fun y => Q y = N)

theorem abs_le_of_sq_le {t N : ℤ} (h : t * t ≤ N) : -N ≤ t ∧ t ≤ N := by
  constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]

theorem mem_sphere {N : ℤ} {y : V} : y ∈ sphere N ↔ Q y = N := by
  constructor
  · intro h
    exact (mem_filter.1 h).2
  · intro h
    refine mem_filter.2 ⟨?_, h⟩
    unfold Q at h
    have ha := abs_le_of_sq_le (t := y.a) (N := N) (by nlinarith [mul_self_nonneg y.b, mul_self_nonneg y.c, mul_self_nonneg y.d])
    have hb := abs_le_of_sq_le (t := y.b) (N := N) (by nlinarith [mul_self_nonneg y.a, mul_self_nonneg y.c, mul_self_nonneg y.d])
    have hc := abs_le_of_sq_le (t := y.c) (N := N) (by nlinarith [mul_self_nonneg y.a, mul_self_nonneg y.b, mul_self_nonneg y.d])
    have hd := abs_le_of_sq_le (t := y.d) (N := N) (by nlinarith [mul_self_nonneg y.a, mul_self_nonneg y.b, mul_self_nonneg y.c])
    refine mem_image.2 ⟨(y.a, y.b, y.c, y.d), ?_, rfl⟩
    simp only [mem_product, mem_Icc]
    exact ⟨ha, hb, hc, hd⟩

/-- The `N`-th theta coefficient of the weight `f`. -/
def theta (N : ℤ) (f : V → ℤ) : ℤ := ∑ y ∈ sphere N, f y

theorem theta_sub (N : ℤ) (f g : V → ℤ) : theta N (fun y => f y - g y) = theta N f - theta N g := by
  simp [theta, sum_sub_distrib]

theorem theta_smul (N : ℤ) (e : ℤ) (f : V → ℤ) : theta N (fun y => e * f y) = e * theta N f := by
  simp [theta, mul_sum]

theorem theta_list_sum {α : Type*} (N : ℤ) (L : List α) (F : α → V → ℤ) :
    theta N (fun y => (L.map fun x => F x y).sum) = (L.map fun x => theta N (F x)).sum := by
  induction L with
  | nil => simp [theta]
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    simp [theta, sum_add_distrib]

/-! ## Invariance under the signed permutations -/

theorem sg_sq (s : Bool) (t : ℤ) : sg s t * sg s t = t * t := by
  cases s <;> simp [sg]

theorem sg_sg (s s' : Bool) (t : ℤ) : sg s (sg s' t) = sg (xor s s') t := by
  cases s <;> cases s' <;> simp [sg]

theorem get_act (g : SP) (y : V) (i : Fin 3) : get (act g y) i = sg (sf g i) (get y (pf g i)) := by
  fin_cases i <;> rfl

theorem act_comp (g h : SP) (y : V) : act (comp g h) y = act g (act h y) := by
  have e : act g (act h y) = ⟨sg g.s0 (get (act h y) g.p0), sg g.s1 (get (act h y) g.p1),
      sg g.s2 (get (act h y) g.p2), sg g.s3 (act h y).d⟩ := rfl
  rw [e, get_act, get_act, get_act]
  simp only [sg_sg, act, comp]

theorem act_id (y : V) : act idSP y = y := by
  rfl

/-- The data of a signed permutation with `p` a permutation of `{0, 1, 2}`. -/
def SP.isPerm (g : SP) : Bool := g.p0 != g.p1 && g.p0 != g.p2 && g.p1 != g.p2

theorem Q_act (g : SP) (hg : g.isPerm = true) (y : V) : Q (act g y) = Q y := by
  obtain ⟨p0, p1, p2, s0, s1, s2, s3⟩ := g
  simp only [SP.isPerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hg
  simp only [Q, act, sg_sq]
  fin_cases p0 <;> fin_cases p1 <;> fin_cases p2 <;> simp_all [get] <;> ring

theorem G_isPerm : ∀ g ∈ G, g.isPerm = true := by
  decide +kernel

/-- Every element of `G` has an inverse in `G`. -/
theorem G_inv : ∀ g ∈ G, ∃ g' ∈ G, comp g' g = idSP ∧ comp g g' = idSP := by
  decide +kernel

theorem theta_act (N : ℤ) (f : V → ℤ) {g : SP} (hg : g ∈ G) :
    theta N (fun y => f (act g y)) = theta N f := by
  obtain ⟨g', -, h1, h2⟩ := G_inv g hg
  have hp := G_isPerm g hg
  unfold theta
  refine sum_nbij' (act g) (act g') ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simpa [mem_sphere, Q_act g hp] using hy
  · intro y hy
    have : Q (act g (act g' y)) = Q (act g' y) := Q_act g hp _
    rw [← act_comp, h2, act_id] at this
    simpa [mem_sphere, ← this] using hy
  · intro y _
    rw [← act_comp, h1, act_id]
  · intro y _
    rw [← act_comp, h2, act_id]
  · intro y _
    rfl

/-! ## The reflection on the cosets `a + 20 L` -/

theorem Bn_refl {y : V} (hy : Bn y % 4 = 0) : Bn (refl y) = -Bn y := by
  simp only [Bn, refl] at hy ⊢
  omega

theorem refl_refl {y : V} (hy : Bn y % 4 = 0) : refl (refl y) = y := by
  ext <;> simp only [refl, Bn] at hy ⊢ <;> omega

theorem Q_refl {y : V} (hy : Bn y % 4 = 0) : Q (refl y) = Q y := by
  obtain ⟨m, hm⟩ : ∃ m, Bn y = 4 * m := ⟨Bn y / 4, by omega⟩
  have hd : Bn y / 4 = m := by omega
  simp only [Q, refl, hd]
  simp only [Bn] at hm
  linear_combination (-2 * m) * hm

theorem ind_ne_zero {a y : V} (h : ind a y ≠ 0) :
    (y.a - a.a) % 20 = 0 ∧ (y.b - a.b) % 20 = 0 ∧ (y.c - a.c) % 20 = 0 ∧ (y.d - a.d) % 20 = 0 ∧
      (y.a - a.a + (y.b - a.b) + (y.c - a.c) + (y.d - a.d)) % 80 = 0 := by
  unfold ind at h
  split_ifs at h with hc
  · simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using hc
  · exact absurd rfl h

theorem ind_eq_of {a y : V}
    (h : (y.a - a.a) % 20 = 0 ∧ (y.b - a.b) % 20 = 0 ∧ (y.c - a.c) % 20 = 0 ∧ (y.d - a.d) % 20 = 0 ∧
      (y.a - a.a + (y.b - a.b) + (y.c - a.c) + (y.d - a.d)) % 80 = 0) : ind a y = 1 := by
  unfold ind
  rw [if_pos]
  simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using h

theorem ind_values (a y : V) : ind a y = 0 ∨ ind a y = 1 := by
  unfold ind; split_ifs <;> simp

/-- `refl` maps `a + 20 L` onto `refl a + 20 L` (for `a ∈ L`). -/
theorem ind_refl {a y : V} (ha : Bn a % 4 = 0) (hy : Bn y % 4 = 0) : ind (refl a) (refl y) = ind a y := by
  rcases ind_values a y with h0 | h1
  · rcases ind_values (refl a) (refl y) with h0' | h1'
    · rw [h0, h0']
    · exfalso
      have h := ind_ne_zero (a := refl a) (y := refl y) (by rw [h1']; norm_num)
      have : ind a y = 1 := by
        apply ind_eq_of
        simp only [refl, Bn] at h ha hy
        omega
      omega
  · rw [h1]
    apply ind_eq_of
    have h := ind_ne_zero (a := a) (y := y) (by rw [h1]; norm_num)
    simp only [refl, Bn] at h ha hy ⊢
    omega

theorem mem_L_of_ind {a y : V} (ha : Bn a % 4 = 0) (h : ind a y ≠ 0) : Bn y % 4 = 0 := by
  have := ind_ne_zero h
  simp only [Bn] at ha ⊢
  omega

theorem theta_ind_L (N : ℤ) {a : V} (ha : Bn a % 4 = 0) :
    theta N (ind a) = ∑ y ∈ (sphere N).filter (fun y => Bn y % 4 = 0), ind a y := by
  unfold theta
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (mem_L_of_ind ha hne)

/-- `θ(a + 20 L) = θ(refl a + 20 L)`. -/
theorem theta_ind_refl (N : ℤ) {a : V} (ha : Bn a % 4 = 0) : theta N (ind (refl a)) = theta N (ind a) := by
  have ha' : Bn (refl a) % 4 = 0 := by rw [Bn_refl ha]; omega
  rw [theta_ind_L N ha', theta_ind_L N ha]
  refine sum_nbij' refl refl ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_sphere] at hy ⊢
    exact ⟨by rw [Q_refl hy.2, hy.1], by rw [Bn_refl hy.2]; omega⟩
  · intro y hy
    simp only [mem_filter, mem_sphere] at hy ⊢
    exact ⟨by rw [Q_refl hy.2, hy.1], by rw [Bn_refl hy.2]; omega⟩
  · intro y hy
    simp only [mem_filter] at hy
    exact refl_refl hy.2
  · intro y hy
    simp only [mem_filter] at hy
    exact refl_refl hy.2
  · intro y hy
    simp only [mem_filter] at hy
    have h := ind_refl ha (show Bn (refl y) % 4 = 0 by rw [Bn_refl hy.2]; omega)
    rw [refl_refl hy.2] at h
    exact h

theorem theta_rel1 (N : ℤ) {ac : V × ℤ} (ha : Bn ac.1 % 4 = 0) : theta N (rel1 ac) = 0 := by
  have : rel1 ac = fun y => ac.2 * (ind ac.1 y - ind (refl ac.1) y) := rfl
  rw [this, theta_smul, theta_sub, theta_ind_refl N ha]
  ring

theorem theta_R (N : ℤ) (rels : List (V × ℤ)) (h : rels.all (fun ac => Bn ac.1 % 4 == 0) = true) :
    theta N (R rels) = 0 := by
  have : R rels = fun y => (rels.map fun ac => rel1 ac y).sum := rfl
  rw [this, theta_list_sum]
  rw [List.all_eq_true] at h
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨ac, hac, rfl⟩ := List.mem_map.1 hx
  exact theta_rel1 N (by simpa using h ac hac)

/-! ## Averaging over `G` -/

theorem theta_H (N : ℤ) (f : V → ℤ) : theta N (H f) = G.length * theta N f := by
  have : H f = fun y => (G.map fun g => f (act g y)).sum := rfl
  rw [this, theta_list_sum]
  have : ∀ g ∈ G, theta N (fun y => f (act g y)) = theta N f := fun g hg => theta_act N f hg
  rw [List.map_congr_left this]
  simp

end Pi
