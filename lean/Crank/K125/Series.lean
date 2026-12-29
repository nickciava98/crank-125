import Mathlib
import Crank.K125.Eval
/-! # Serie di potenze troncate e forme prodotto `F_e`

Una serie troncata all'ordine `N` è un `Array R` di lunghezza `N+1` (coefficienti di `q^0 … q^N`).
Per un vettore di esponenti `e = [(j, e_j)]` la serie
`F_e(z,q) = ∏_{k≥1} ∏_j (1 - z^j q^k)^(-e_j)`
è *definita* qui come `Fser y e N`, con `y j` al posto di `z^j`: prodotto troncato dei fattori
`∏_{k=1}^{N} 1/(1 - y q^k)` (potenza `e_j`) o `∏_{k=1}^{N} (1 - y q^k)` (potenza `-e_j`).
I fattori con `k > N` non toccano i coefficienti fino a `q^N`, quindi il troncamento è esatto;
nulla si dimostra sui prodotti infiniti. -/
namespace Crank.K125.Prod
open Crank.K125

section Gen
variable {R S : Type*} [CommRing R] [CommRing S]

/-- `f 0 + … + f (n-1)`. -/
def sumR (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => sumR f n + f n

/-- Serie troncata all'ordine `N` dai suoi coefficienti. -/
def mk (N : ℕ) (f : ℕ → R) : Array R := Array.ofFn fun n : Fin (N + 1) => f n

/-- La serie `1`. -/
def one (N : ℕ) : Array R := mk N fun n => if n = 0 then 1 else 0

/-- Moltiplica per `1/(1 - y q^k)` (`k ≥ 1`): `g_n = ∑_{ik ≤ n} y^i f_{n-ik}`. -/
def divStep (y : R) (k N : ℕ) (f : Array R) : Array R :=
  mk N fun n => sumR (fun i => y ^ i * f.getD (n - i * k) 0) (n / k + 1)

/-- Moltiplica per `1 - y q^k`: `g_n = f_n - y f_{n-k}`. -/
def mulStep (y : R) (k N : ℕ) (f : Array R) : Array R :=
  mk N fun n => if k ≤ n then f.getD n 0 - y * f.getD (n - k) 0 else f.getD n 0

/-- `∏_{k=1}^{N} 1/(1 - y q^k)` troncato. -/
def pser (y : R) (N : ℕ) : Array R :=
  (List.range N).foldl (fun f k => divStep y (k + 1) N f) (one N)

/-- `∏_{k=1}^{N} (1 - y q^k)` troncato. -/
def qser (y : R) (N : ℕ) : Array R :=
  (List.range N).foldl (fun f k => mulStep y (k + 1) N f) (one N)

/-- Prodotto troncato. -/
def mulT (a b : Array R) (N : ℕ) : Array R :=
  mk N fun n => sumR (fun i => a.getD i 0 * b.getD (n - i) 0) (n + 1)

/-- Potenza troncata. -/
def powT (a : Array R) (N : ℕ) : ℕ → Array R
  | 0 => one N
  | m + 1 => mulT (powT a N m) a N

/-- Il fattore di `(j, e_j)`: `pser (y j)^{e_j}` o `qser (y j)^{-e_j}`. -/
def factor (y : ℤ → R) (N : ℕ) (p : ℤ × ℤ) : Array R :=
  if 0 ≤ p.2 then powT (pser (y p.1) N) N p.2.toNat else powT (qser (y p.1) N) N (-p.2).toNat

/-- `F_e` troncata all'ordine `N`. -/
def Fser (y : ℤ → R) (e : List (ℤ × ℤ)) (N : ℕ) : Array R :=
  e.foldl (fun acc p => mulT acc (factor y N p) N) (one N)

/-! ## Naturalità rispetto a un omomorfismo di anelli -/

variable (φ : R →+* S)

theorem map_sumR (f : ℕ → R) (n : ℕ) : φ (sumR f n) = sumR (fun i => φ (f i)) n := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => simp [sumR, ih]

theorem getD_map (a : Array R) (i : ℕ) : (a.map φ).getD i 0 = φ (a.getD i 0) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[i]? <;> simp

theorem map_mk (N : ℕ) (f : ℕ → R) : (mk N f).map φ = mk N fun n => φ (f n) := by
  simp [mk, Array.map_ofFn, Function.comp_def]

theorem map_one (N : ℕ) : (one N : Array R).map φ = one N := by
  rw [one, map_mk, one]
  congr 1
  funext n
  split_ifs <;> simp

theorem map_divStep (y : R) (k N : ℕ) (f : Array R) :
    (divStep y k N f).map φ = divStep (φ y) k N (f.map φ) := by
  simp only [divStep, map_mk, map_sumR, map_mul, map_pow, getD_map]

theorem map_mulStep (y : R) (k N : ℕ) (f : Array R) :
    (mulStep y k N f).map φ = mulStep (φ y) k N (f.map φ) := by
  rw [mulStep, map_mk, mulStep]
  congr 1
  funext n
  split_ifs <;> simp only [getD_map, map_sub, map_mul]

theorem map_foldl {α : Type*} (l : List α) (F : Array R → α → Array R)
    (G : Array S → α → Array S) (h : ∀ a x, (F a x).map φ = G (a.map φ) x) (a : Array R) :
    (l.foldl F a).map φ = l.foldl G (a.map φ) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [List.foldl, ih, h]

theorem map_pser (y : R) (N : ℕ) : (pser y N).map φ = pser (φ y) N := by
  rw [pser, map_foldl φ _ _ (fun f k => divStep (φ y) (k + 1) N f)
    (fun a x => map_divStep φ y _ N a), map_one, pser]

theorem map_qser (y : R) (N : ℕ) : (qser y N).map φ = qser (φ y) N := by
  rw [qser, map_foldl φ _ _ (fun f k => mulStep (φ y) (k + 1) N f)
    (fun a x => map_mulStep φ y _ N a), map_one, qser]

theorem map_mulT (a b : Array R) (N : ℕ) : (mulT a b N).map φ = mulT (a.map φ) (b.map φ) N := by
  simp only [mulT, map_mk, map_sumR, map_mul, getD_map]

theorem map_powT (a : Array R) (N m : ℕ) : (powT a N m).map φ = powT (a.map φ) N m := by
  induction m with
  | zero => exact map_one φ N
  | succ m ih => rw [powT, map_mulT, ih, powT]

theorem map_factor (y : ℤ → R) (N : ℕ) (p : ℤ × ℤ) :
    (factor y N p).map φ = factor (fun j => φ (y j)) N p := by
  unfold factor
  split_ifs <;> simp [map_powT, map_pser, map_qser]

theorem map_Fser (y : ℤ → R) (e : List (ℤ × ℤ)) (N : ℕ) :
    (Fser y e N).map φ = Fser (fun j => φ (y j)) e N := by
  rw [Fser, map_foldl φ _ _ (fun acc p => mulT acc (factor (fun j => φ (y j)) N p) N)
    (fun a x => by rw [map_mulT, map_factor]), map_one, Fser]

theorem getD_Fser (y : ℤ → R) (e : List (ℤ × ℤ)) (N n : ℕ) :
    φ ((Fser y e N).getD n 0) = (Fser (fun j => φ (y j)) e N).getD n 0 := by
  rw [← getD_map, map_Fser]

end Gen

/-! ## La distribuzione `D_e` in `ℤ[ℤ/125]` -/

/-- Gli indici `j = -3, …, 3`. -/
def js : List ℤ := [-3, -2, -1, 0, 1, 2, 3]

/-- `z^j` in `ℤ[ℤ/125]`. -/
noncomputable def y0 (j : ℤ) : AddMonoidAlgebra ℤ (ZMod 125) := AddMonoidAlgebra.single (j : ZMod 125) 1

/-- `D_e = [q^124] F_e(z,q)` ridotto in `ℤ[ℤ/125]`: il coefficiente di `r` conta le classi `≡ r (mod 125)`. -/
noncomputable def Dist (e : List ℤ) : AddMonoidAlgebra ℤ (ZMod 125) :=
  (Fser y0 (js.zip e) 124).getD 124 0

/-- I vettori `e ∈ {-3..3}^n`. -/
def cube : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => js.flatMap fun x => (cube n).map (x :: ·)

/-- I 59 710 vettori `e ∈ {-3..3}^7` con `∑ e_j = 1`. -/
def Theta : List (List ℤ) := (cube 7).filter fun e => e.sum = 1

/-! ## Valutazione in `ZMod P` -/

/-- Primo `≡ 1 (mod 125)`. -/
abbrev P : ℕ := 2147482501

/-- `g = 2^((P-1)/25)`, di ordine 25. -/
def g : ZMod P := 1630951676

theorem g_pow : g ^ 125 = 1 := by decide

theorem g_unit : IsUnit (g - 1) := isUnit_iff_exists_inv.mpr ⟨1650645036, by decide⟩

theorem pow_mod125 (n : ℕ) : g ^ (n % 125) = g ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 125, pow_add, pow_mul, g_pow, one_pow, mul_one]

/-- Il carattere `r ↦ g^r` di `ℤ/125`. -/
def chi : Multiplicative (ZMod 125) →* ZMod P where
  toFun r := g ^ (Multiplicative.toAdd r).val
  map_one' := by simp
  map_mul' a b := by simp only [toAdd_mul, ZMod.val_add, pow_mod125, pow_add]

theorem chi_apply (r : Multiplicative (ZMod 125)) : chi r = g ^ (Multiplicative.toAdd r).val := rfl

/-- La valutazione `ℤ[ℤ/125] → ZMod P`, `z ↦ g`. -/
noncomputable def phi : AddMonoidAlgebra ℤ (ZMod 125) →+* ZMod P :=
  (AddMonoidAlgebra.lift ℤ (ZMod P) (ZMod 125) chi).toRingHom

/-- `g^j` in `ZMod P`. -/
def yP (j : ℤ) : ZMod P := g ^ (j : ZMod 125).val

theorem phi_y0 (j : ℤ) : phi (y0 j) = yP j := by
  simp [phi, y0, yP, chi_apply]

/-- `Fin 125 ≃ ZMod 125`, `r ↦ r`. -/
noncomputable def finZ : Fin 125 ≃ ZMod 125 :=
  Equiv.ofBijective (fun r : Fin 125 => ((r : ℕ) : ZMod 125)) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => Fin.ext (by
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt,
          Nat.mod_eq_of_lt b.isLt] at this), by simp⟩

theorem phi_eval (x : AddMonoidAlgebra ℤ (ZMod 125)) :
    phi x = ev (fun r : Fin 125 => x.coeff ((r : ℕ) : ZMod 125)) g := by
  rw [phi, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_apply,
    Finsupp.sum_fintype _ (fun a b => b • chi (Multiplicative.ofAdd a)) (fun _ => zero_smul _ _), ev]
  refine (Fintype.sum_equiv finZ _ _ (fun r => ?_)).symm
  show _ = x.coeff ((r : ℕ) : ZMod 125) • chi (Multiplicative.ofAdd ((r : ℕ) : ZMod 125))
  rw [chi_apply, zsmul_eq_mul, toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt]

theorem phi_Dist (e : List ℤ) : phi (Dist e) = (Fser yP (js.zip e) 124).getD 124 0 := by
  rw [Dist, getD_Fser]
  simp only [phi_y0]

/-! ## Il lato calcolabile: fattori precalcolati -/

/-- Le coppie `(j, e_j) ∈ {-3..3}²`. -/
def pairs : List (ℤ × ℤ) := js.flatMap fun j => js.map fun x => (j, x)

/-- Tabella dei 49 fattori in `ZMod P`. -/
def tab : List ((ℤ × ℤ) × Array (ZMod P)) := pairs.map fun p => (p, factor yP 124 p)

/-- Ricerca nella tabella (se manca, si calcola). -/
def look : List ((ℤ × ℤ) × Array (ZMod P)) → ℤ × ℤ → Array (ZMod P)
  | [], p => factor yP 124 p
  | (q, v) :: t, p => if q = p then v else look t p

theorem look_eq (L : List ((ℤ × ℤ) × Array (ZMod P)))
    (hL : ∀ x ∈ L, x.2 = factor yP 124 x.1) (p : ℤ × ℤ) : look L p = factor yP 124 p := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨q, v⟩ := x
    simp only [look]
    split_ifs with h
    · subst h; exact hL (q, v) (by simp)
    · exact ih fun x hx => hL x (by simp [hx])

theorem look_tab (p : ℤ × ℤ) : look tab p = factor yP 124 p :=
  look_eq _ (fun x hx => by
    simp only [tab, List.mem_map] at hx
    obtain ⟨q, -, rfl⟩ := hx
    rfl) p

/-- `Fser yP` con i fattori presi dalla tabella. -/
def FserT (e : List (ℤ × ℤ)) : Array (ZMod P) :=
  e.foldl (fun acc p => mulT acc (look tab p) 124) (one 124)

theorem FserT_eq (e : List (ℤ × ℤ)) : FserT e = Fser yP e 124 := by
  simp only [FserT, Fser, look_tab]

/-- Controllo diretto su una lista di vettori (lento: solo per prove su campioni). -/
def checkL (l : List (List ℤ)) : Bool := l.all fun e => (FserT (js.zip e)).getD 124 0 != 0

/-! ## Spezzare il prodotto: `[q^N](A·B) = ∑ a_i b_{N-i}` -/

section Split
open PowerSeries
variable {R : Type*} [CommRing R]

/-- `∑_{i ≤ N} a_i b_{N-i}`. -/
def dot (a b : Array R) (N : ℕ) : R := sumR (fun i => a.getD i 0 * b.getD (N - i) 0) (N + 1)

theorem sumR_eq (f : ℕ → R) (n : ℕ) : sumR f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumR, ih, Finset.sum_range_succ]

theorem getD_mk {N n : ℕ} (f : ℕ → R) (h : n ≤ N) : (mk N f).getD n 0 = f n := by
  simp [mk, Array.getD_eq_getD_getElem?, Nat.lt_succ_of_le h]

/-- La serie formale di un array. -/
noncomputable def toPS (a : Array R) : R⟦X⟧ := PowerSeries.mk fun i => a.getD i 0

/-- Uguaglianza dei coefficienti fino a `q^N`. -/
def EqN (N : ℕ) (A B : R⟦X⟧) : Prop := ∀ n ≤ N, coeff n A = coeff n B

theorem EqN.trans {N : ℕ} {A B C : R⟦X⟧} (h₁ : EqN N A B) (h₂ : EqN N B C) : EqN N A C :=
  fun n hn => (h₁ n hn).trans (h₂ n hn)

theorem EqN.mul {N : ℕ} {A A' B B' : R⟦X⟧} (hA : EqN N A A') (hB : EqN N B B') :
    EqN N (A * B) (A' * B') := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hA x.1 ((Nat.le_of_lt_succ (Finset.Nat.antidiagonal.fst_lt hx)).trans hn),
    hB x.2 ((Nat.le_of_lt_succ (Finset.Nat.antidiagonal.snd_lt hx)).trans hn)]

theorem coeff_toPS_mul (a b : Array R) (n : ℕ) :
    coeff n (toPS a * toPS b) = sumR (fun i => a.getD i 0 * b.getD (n - i) 0) (n + 1) := by
  rw [coeff_mul, sumR_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (toPS a) * coeff j (toPS b))]
  simp [toPS]

theorem eqN_mulT (a b : Array R) (N : ℕ) : EqN N (toPS (mulT a b N)) (toPS a * toPS b) := by
  intro n hn
  rw [coeff_toPS_mul, toPS, coeff_mk, mulT, getD_mk _ hn]

theorem eqN_one (N : ℕ) : EqN N (toPS (one N : Array R)) 1 := by
  intro n hn
  rw [toPS, coeff_mk, one, getD_mk _ hn, coeff_one]

theorem eqN_foldl (fac : ℤ × ℤ → Array R) (N : ℕ) (l : List (ℤ × ℤ)) (acc : Array R) :
    EqN N (toPS (l.foldl (fun acc p => mulT acc (fac p) N) acc))
      (toPS acc * (l.map fun p => toPS (fac p)).prod) := by
  induction l generalizing acc with
  | nil => intro n _; simp
  | cons p l ih =>
    refine (ih _).trans ?_
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    exact (eqN_mulT _ _ N).mul fun _ _ => rfl

theorem foldl_append_getD (fac : ℤ × ℤ → Array R) (N : ℕ) (l₁ l₂ : List (ℤ × ℤ)) :
    ((l₁ ++ l₂).foldl (fun acc p => mulT acc (fac p) N) (one N)).getD N 0 =
      dot (l₁.foldl (fun acc p => mulT acc (fac p) N) (one N))
        (l₂.foldl (fun acc p => mulT acc (fac p) N) (one N)) N := by
  have e := ((eqN_foldl fac N (l₁ ++ l₂) (one N)).trans ((eqN_one N).mul fun _ _ => rfl)) N le_rfl
  have e₁ := (eqN_foldl fac N l₁ (one N)).trans ((eqN_one N).mul fun _ _ => rfl)
  have e₂ := (eqN_foldl fac N l₂ (one N)).trans ((eqN_one N).mul fun _ _ => rfl)
  have e₃ := (e₁.mul e₂) N le_rfl
  rw [toPS, coeff_mk] at e
  rw [e, dot, ← coeff_toPS_mul, e₃, List.map_append, List.prod_append, one_mul, one_mul,
    one_mul]

end Split

/-! ## Il controllo veloce: metà sinistra (`j = -3..-1`) per metà destra (`j = 0..3`) -/

def js₁ : List ℤ := [-3, -2, -1]
def js₂ : List ℤ := [0, 1, 2, 3]

/-- Le 343 metà sinistre con la loro serie. -/
def LA : List (List ℤ × Array (ZMod P)) := (cube 3).map fun e => (e, FserT (js₁.zip e))

/-- Le 2401 metà destre con la loro serie. -/
def LB : List (List ℤ × Array (ZMod P)) := (cube 4).map fun e => (e, FserT (js₂.zip e))

/-- Il certificato: per ogni coppia con somma 1, `[q^124] F_e(g,q) = ∑ a_i b_{124-i} ≠ 0`. -/
def check : Bool :=
  LA.all fun a => LB.all fun b => a.1.sum + b.1.sum != 1 || dot a.2 b.2 124 != 0

theorem length_of_mem_cube {n : ℕ} {e : List ℤ} (h : e ∈ cube n) : e.length = n := by
  induction n generalizing e with
  | zero => simp [cube] at h; simp [h]
  | succ n ih =>
    simp only [cube, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, -, t, ht, rfl⟩ := h
    simp [ih ht]

theorem split_of_mem_cube (m n : ℕ) {e : List ℤ} (h : e ∈ cube (m + n)) :
    ∃ e₁ ∈ cube m, ∃ e₂ ∈ cube n, e = e₁ ++ e₂ := by
  induction m generalizing e with
  | zero => exact ⟨[], by simp [cube], e, by simpa using h, rfl⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    simp only [cube, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, hx, t, ht, rfl⟩ := h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := ih ht
    refine ⟨x :: e₁, ?_, e₂, h₂, rfl⟩
    simp only [cube, List.mem_flatMap, List.mem_map]
    exact ⟨x, hx, e₁, h₁, rfl⟩

theorem ne_zero_of_check (hc : check = true) (e : List ℤ) (he : e ∈ Theta) :
    (FserT (js.zip e)).getD 124 0 ≠ 0 := by
  simp only [Theta, List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨hcube, hsum⟩ := he
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := split_of_mem_cube 3 4 hcube
  have hz : js.zip (e₁ ++ e₂) = js₁.zip e₁ ++ js₂.zip e₂ :=
    show List.zip (js₁ ++ js₂) (e₁ ++ e₂) = _ from
      List.zip_append (by simp [js₁, length_of_mem_cube h₁])
  rw [hz]
  show ((js₁.zip e₁ ++ js₂.zip e₂).foldl (fun acc p => mulT acc (look tab p) 124) (one 124)).getD
    124 0 ≠ 0
  rw [foldl_append_getD]
  have := List.all_eq_true.mp (List.all_eq_true.mp hc _ (List.mem_map_of_mem h₁)) _
    (List.mem_map_of_mem h₂)
  rw [List.sum_append] at hsum
  simpa [hsum, FserT] using this

end Crank.K125.Prod
