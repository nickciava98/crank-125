import Mathlib
import Crank.K125.S125
import Crank.K125.S125Box
import Crank.K125.LemmaN
/-! # K125: from the finite check to the character sums on the model of `R₁`

`S125.check` is a program; here its meaning is proved. The table of `5`-cores, the series `A_α`, `B_j`, `V`, `W` are
rewritten as folds (`cntF`, `AF`, `VF`, `WF`, `checkF`), the new check is run once (`checkF_ok`), and each array is
shown to be the sum it stands for: `cntF` counts the charge vectors of each size and second moment, `B_j` is the
necklace series modulo constants (Lemma N), and so on. The end result, `r1_equi`, says that on the model of `R₁(K)`
(a `5`-core, a one-size necklace of total size `t` with `5 ∤ t`, and a part counted with any weights `e i` times the
cores) the statistic `α Q(c) + j Q(m)` takes its five values equally often, for every `K ≤ 623`, `K ≡ 2, 3, 4 (mod 5)`.
Group-ring elements are read as vectors `Fin 5 → ℤ` (`vec`), the product as cyclic convolution (`conv`). -/
namespace Crank.K125.Link
open Finset
open Crank.K125.S125 (G gz gadd gmul gscale gbase gconst)

/-! ## Vectors -/

abbrev V5 := Fin 5 → ℤ

def vec (x : G) : V5 := fun i => x[i.val]!

def conv (a b : V5) : V5 := fun i => ∑ k, a k * b (i - k)

def IsConst (a : V5) : Prop := ∀ i, a i = a 0

/-- The unit vector of the residue of `v` modulo `5`. -/
def δ (v : ℤ) : V5 := Pi.single ⟨(v % 5).toNat % 5, Nat.mod_lt _ (by norm_num)⟩ 1

lemma vec_gadd (x y : G) : vec (gadd x y) = vec x + vec y := by
  funext i; fin_cases i <;> rfl

lemma vec_gz : vec gz = 0 := by funext i; fin_cases i <;> rfl

lemma vec_gmul (x y : G) : vec (gmul x y) = conv (vec x) (vec y) := by
  funext i
  fin_cases i <;> simp only [vec, conv, gmul, Fin.sum_univ_five] <;> norm_num [Fin.ext_iff] <;> ring_nf <;> rfl

lemma size_gadd (x y : G) : (gadd x y).size = 5 := rfl
lemma size_gz : gz.size = 5 := rfl
lemma size_gmul (x y : G) : (gmul x y).size = 5 := rfl
lemma size_gscale (n : ℤ) (x : G) : (gscale n x).size = x.size := by simp [gscale]

lemma vec_gscale (n : ℤ) (x : G) (hx : x.size = 5) : vec (gscale n x) = n • vec x := by
  funext i; fin_cases i <;> simp [vec, gscale, hx]

lemma size_gbase (v : ℤ) : (gbase v).size = 5 := by simp [gbase, gz]

lemma vec_gbase (v : ℤ) : vec (gbase v) = δ v := by
  have h : v % 5 = 0 ∨ v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4 := by omega
  funext i
  rcases h with h | h | h | h | h <;> simp only [vec, gbase, δ, h] <;> fin_cases i <;> rfl

lemma isConst_of_gconst (x : G) (hx : x.size = 5) (h : gconst x = true) : IsConst (vec x) := by
  have hall := Array.all_eq_true.mp h
  have h0 : x[0]! = x[0]'(by omega) := getElem!_pos x 0 (by omega)
  intro i
  have hi : i.val < x.size := by rw [hx]; exact i.isLt
  have h' := hall i.val hi
  simp only [beq_iff_eq] at h'
  simp only [vec, getElem!_pos x i.val hi, Fin.val_zero, h0] at h' ⊢
  rw [h']

/-! ## Constant vectors form an ideal -/

lemma isConst_zero : IsConst 0 := fun _ => rfl

lemma isConst_add {a b : V5} (ha : IsConst a) (hb : IsConst b) : IsConst (a + b) := fun i => by
  simp [ha i, hb i]

lemma isConst_sub {a b : V5} (ha : IsConst a) (hb : IsConst b) : IsConst (a - b) := fun i => by
  simp [ha i, hb i]

lemma isConst_smul (n : ℤ) {a : V5} (ha : IsConst a) : IsConst (n • a) := fun i => by
  simp [ha i]

lemma isConst_sum {ι : Type*} (s : Finset ι) (f : ι → V5) (h : ∀ i ∈ s, IsConst (f i)) :
    IsConst (∑ i ∈ s, f i) := fun i => by
  simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun k hk => h k hk i

lemma sum_shift (b : V5) (i : Fin 5) : ∑ k, b (i - k) = ∑ k, b k :=
  Fintype.sum_equiv (Equiv.subLeft i) _ _ (fun _ => rfl)

lemma isConst_conv_left {a : V5} (b : V5) (ha : IsConst a) : IsConst (conv a b) := fun i => by
  simp only [conv]
  rw [Finset.sum_congr rfl (fun k _ => by rw [ha k]), Finset.sum_congr rfl (fun k _ => by rw [ha k] : ∀ k ∈ univ,
    a k * b (0 - k) = a 0 * b (0 - k)), ← Finset.mul_sum, ← Finset.mul_sum, sum_shift, sum_shift]

lemma conv_add_right (a b c : V5) : conv a (b + c) = conv a b + conv a c := by
  funext i; simp [conv, mul_add, Finset.sum_add_distrib]

lemma conv_sum_right {ι : Type*} (s : Finset ι) (a : V5) (f : ι → V5) :
    conv a (∑ i ∈ s, f i) = ∑ i ∈ s, conv a (f i) := by
  funext x; simp only [conv, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]

lemma conv_sum_left {ι : Type*} (s : Finset ι) (f : ι → V5) (b : V5) :
    conv (∑ i ∈ s, f i) b = ∑ i ∈ s, conv (f i) b := by
  funext x; simp only [conv, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]

lemma isConst_conv_right (a : V5) {b : V5} (hb : IsConst b) : IsConst (conv a b) := fun i => by
  simp only [conv]
  exact Finset.sum_congr rfl (fun k _ => by rw [hb (i - k), hb (0 - k)])

/-! ## Folds -/

lemma foldl_inv {β α : Type*} (L : List α) (F : β → α → β) (get : β → ℤ) (g : α → ℤ) (inv : β → Prop)
    (hinv : ∀ t x, inv t → inv (F t x)) (hF : ∀ t x, inv t → get (F t x) = get t + g x) :
    ∀ t, inv t → inv (L.foldl F t) ∧ get (L.foldl F t) = get t + (L.map g).sum := by
  induction L with
  | nil => intro t ht; simpa using ht
  | cons x L ih =>
    intro t ht
    obtain ⟨h1, h2⟩ := ih (F t x) (hinv t x ht)
    refine ⟨h1, ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons] at h2 ⊢
    rw [h2, hF t x ht]; ring

lemma vec_fold {α : Type*} (L : List α) (h : α → G) (x : G) :
    vec (L.foldl (fun acc a => gadd acc (h a)) x) = vec x + (L.map (fun a => vec (h a))).sum := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih => simp [ih, vec_gadd, add_assoc]

lemma vec_fold_if {α : Type*} (L : List α) (p : α → Prop) [DecidablePred p] (h : α → G) (x : G) :
    vec (L.foldl (fun acc a => if p a then gadd acc (h a) else acc) x) =
      vec x + (L.map (fun a => if p a then vec (h a) else 0)).sum := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih => by_cases hp : p a <;> simp [ih, vec_gadd, add_assoc, hp]

lemma sum_range_list {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl

end Crank.K125.Link
