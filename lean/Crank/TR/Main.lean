import Crank.TR.Growth
import Crank.CA.Main
/-!
**Teorema di trasferimento** (ramo T, preprint §TR), formale.

* (A) `transfer` (in `Abstract`): completamento universale per un sistema di celle qualunque.
* (B) `transfer_T`: per `T = t^a` (`t ∈ {5, 7, 11}`, `a ≥ 2`; e `T = 7` con `K ≥ 2`, `T = 11` con `K ≥ 1`), sulle celle
  a blocchi di periodo `z(T)` di `W_n`, `n = z(T)·K + z(T) − 1`, e **per ogni** statistica `σ` sulle parole:
  `T·(#{y ordinata : σ y ≡ i} + #{x ∈ E_n : s_σ x = i}) = F(n+1)`. Se `σ` è equidistribuita sulle partizioni di `n`
  (`T | p(n)` e classi uguali), le `T` classi di `s_σ` su `E_n` hanno la stessa taglia (`equi_T`).
* (C) `converse_good` (e `converse_cc` per le celle di CC): una statistica sulle non ordinate valida cella per cella si completa sulle ordinate, e il doppio
  completamento ridà i multinsiemi di partenza (`roundtrip`).
* `valid_all_iff`: la forma "per ogni `σ`" vale esattamente quando ogni cella ha al più `|C|/T` ordinate.
* `c5_cell`: per `T = 5` sulle celle di periodo 5 la condizione fallisce (9 ordinate su 25), quindi serve una `σ`
  specifica: il Teorema CC (rank di Dyson, celle con fusioni) è `cc_transfer`.
-/
namespace Crank.TR
open Crank

/-! ### Le celle di CA come sistema di celle -/

theorem cells_CA (z K T : ℕ) (hk : CA.Good z K T) : Cells (wordsOf (z * K + z - 1)) (CA.cell z K) T where
  self x hx := (hk x hx).1.1
  nodup x hx := (hk x hx).1.2.1
  closed x hx := (hk x hx).1.2.2
  dvd x hx := (hk x hx).2.1

theorem count_le_nOrd (T : ℕ) (σ : List ℕ → ℕ) (C : List (List ℕ × List ℕ)) (i : ℕ) :
    (valsA T ordered σ C).count i ≤ CA.nOrd C := by
  have := List.count_le_length (a := i) (l := valsA T ordered σ C)
  rw [length_valsA] at this; exact this

theorem valid_CA (z K T : ℕ) (hk : CA.Good z K T) (σ : List ℕ → ℕ) :
    ValidA (wordsOf (z * K + z - 1)) (CA.cell z K) T ordered σ := by
  intro x hx i _
  exact le_trans (Nat.mul_le_mul_left T (count_le_nOrd T σ _ i)) (hk x hx).2.2

/-- La statistica `s_σ` di CA è il completamento astratto. -/
theorem s_eq (z K T : ℕ) (σ : List ℕ → ℕ) : CA.s z K T σ = sA (CA.cell z K) T ordered σ := rfl

/-- La forma "per ogni `σ`": tutte le `σ` sono valide se e solo se ogni cella ha al più `|C|/T` ordinate. -/
theorem valid_all_iff (W : List (List ℕ)) (cellOf : List ℕ → List (List ℕ × List ℕ)) (T : ℕ) (hT : 0 < T) :
    (∀ σ, ValidA W cellOf T ordered σ) ↔ ∀ x ∈ W, T * CA.nOrd (cellOf x) ≤ (cellOf x).length := by
  constructor
  · intro h x hx
    have := h (fun _ => 0) x hx 0 hT
    have e : (valsA T ordered (fun _ => 0) (cellOf x)).count 0 = CA.nOrd (cellOf x) := by
      unfold valsA CA.nOrd
      rw [List.count_eq_length.mpr (by intro u hu; simp at hu; obtain ⟨_, _, rfl⟩ := hu; simp)]
      simp
    rwa [e] at this
  · intro h σ x hx i _
    exact le_trans (Nat.mul_le_mul_left T (count_le_nOrd T σ _ i)) (h x hx)

theorem filter_E (n : ℕ) (q : List ℕ → Bool) :
    (wordsOf n).filter (fun x => !ordered x && q x) = (CA.E n).filter q := by
  unfold CA.E; rw [List.filter_filter]
  apply List.filter_congr; intro w _; exact Bool.and_comm _ _

/-- **TR (B)**, forma generale: con celle "buone" (`CA.Good`), per ogni `σ`. -/
theorem transfer_good (z K T : ℕ) (hT : 0 < T) (hk : CA.Good z K T) (σ : List ℕ → ℕ) (i : ℕ) (hi : i < T) :
    T * (((wordsOf (z * K + z - 1)).filter (fun y => ordered y && decide (σ y % T = i))).length +
      ((CA.E (z * K + z - 1)).filter (fun x => CA.s z K T σ x = i)).length) = Nat.fib (z * K + z - 1 + 1) := by
  have h := transfer (CA.cell z K) T hT ordered σ _ (wordsOf_nodup _) (cells_CA z K T hk) (valid_CA z K T hk σ) i hi
  rw [filter_E, ← s_eq, wordsOf_length] at h
  exact h

/-- I moduli ammessi: `t^a` con `t ∈ {5, 7, 11}` e `a ≥ 2`; `7` con `K ≥ 2`; `11` con `K ≥ 1`. -/
def Adm (t a K : ℕ) : Prop := (t = 5 ∨ t = 7 ∨ t = 11) ∧ (2 ≤ a ∨ (t = 7 ∧ a = 1 ∧ 2 ≤ K) ∨ (t = 11 ∧ a = 1 ∧ 1 ≤ K))

/-- Per `a ≥ 2` le celle di periodo `z(t^a)` sono buone per `t^a`, per ogni `K` (Lemmi F, O, G: nessun certificato). -/
theorem good_pow (t a K : ℕ) (ht : t = 5 ∨ t = 7 ∨ t = 11) (ha : 2 ≤ a) : CA.Good (zt t a) K (t ^ a) := by
  have hz3 : 3 ≤ zt t a := by
    unfold zt z1
    have : 1 ≤ t ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
    rcases ht with rfl | rfl | rfl <;> simp <;> omega
  obtain ⟨h1, h2⟩ := star_ta t a ht ha
  refine good_gen (zt t a) (t ^ a) K hz3 ?_ h1 h2
  rw [nF_eq _ (by omega)]
  exact dvd_fib_zt t a ht (by omega)

/-- Le celle di periodo `z(t^a)` sono buone per `t^a`; per `a = 1` (`t = 7, 11`) con i certificati di CA. -/
theorem good_T (t a K : ℕ) (h : Adm t a K) : CA.Good (zt t a) K (t ^ a) := by
  obtain ⟨ht, ha⟩ := h
  rcases ha with ha | ⟨rfl, rfl, hK⟩ | ⟨rfl, rfl, hK⟩
  · exact good_pow t a K ht ha
  · exact CA.good7 K hK
  · exact CA.good11 K hK

/-- **Teorema di trasferimento (B) per `a ≥ 2`**, senza certificati: `T = t^a`, ogni `K`, ogni `σ`. -/
theorem transfer_pow (t a K : ℕ) (ht : t = 5 ∨ t = 7 ∨ t = 11) (ha : 2 ≤ a) (σ : List ℕ → ℕ) (i : ℕ)
    (hi : i < t ^ a) :
    t ^ a * (((wordsOf (zt t a * K + zt t a - 1)).filter (fun y => ordered y && decide (σ y % t ^ a = i))).length +
      ((CA.E (zt t a * K + zt t a - 1)).filter (fun x => CA.s (zt t a) K (t ^ a) σ x = i)).length) =
      Nat.fib (zt t a * K + zt t a) := by
  have hT : 0 < t ^ a := pow_pos (by rcases ht with rfl | rfl | rfl <;> norm_num) _
  have hz : 3 ≤ zt t a := by
    unfold zt z1
    have : 1 ≤ t ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
    rcases ht with rfl | rfl | rfl <;> simp <;> omega
  have := transfer_good (zt t a) K (t ^ a) hT (good_pow t a K ht ha) σ i hi
  rwa [show zt t a * K + zt t a - 1 + 1 = zt t a * K + zt t a by omega] at this

/-- **Teorema di trasferimento (B)**: per `T = t^a` ammesso e **ogni** `σ`, con `z = z(T)` e `n = zK + z − 1`. -/
theorem transfer_T (t a K : ℕ) (h : Adm t a K) (σ : List ℕ → ℕ) (i : ℕ) (hi : i < t ^ a) :
    t ^ a * (((wordsOf (zt t a * K + zt t a - 1)).filter (fun y => ordered y && decide (σ y % t ^ a = i))).length +
      ((CA.E (zt t a * K + zt t a - 1)).filter (fun x => CA.s (zt t a) K (t ^ a) σ x = i)).length) =
      Nat.fib (zt t a * K + zt t a) := by
  have hT : 0 < t ^ a := pow_pos (by rcases h.1 with rfl | rfl | rfl <;> norm_num) _
  have hz : 1 ≤ zt t a := by
    unfold zt z1
    have : 1 ≤ t ^ (a - 1) := Nat.one_le_pow _ _ (by rcases h.1 with rfl | rfl | rfl <;> norm_num)
    split_ifs <;> omega
  have := transfer_good (zt t a) K (t ^ a) hT (good_T t a K h) σ i hi
  rwa [show zt t a * K + zt t a - 1 + 1 = zt t a * K + zt t a by omega] at this

/-- **Corollario di equidistribuzione**: se `σ` è equidistribuita mod `T` sulle ordinate, lo è `s_σ` su `E_n`. -/
theorem equi_good (z K T : ℕ) (hT : 0 < T) (hk : CA.Good z K T) (σ : List ℕ → ℕ)
    (hσ : ∀ i < T, T * ((wordsOf (z * K + z - 1)).filter (fun y => ordered y && decide (σ y % T = i))).length =
      ((wordsOf (z * K + z - 1)).filter ordered).length) (i : ℕ) (hi : i < T) :
    T * ((CA.E (z * K + z - 1)).filter (fun x => CA.s z K T σ x = i)).length = (CA.E (z * K + z - 1)).length := by
  have h := transfer_good z K T hT hk σ i hi
  have h2 := hσ i hi
  have h3 := CA.E_len' (z * K + z - 1)
  rw [wordsOf_length] at h3
  rw [Nat.mul_add] at h
  omega

/-- Equidistribuzione per `a ≥ 2`, senza certificati. -/
theorem equi_pow (t a K : ℕ) (ht : t = 5 ∨ t = 7 ∨ t = 11) (ha : 2 ≤ a) (σ : List ℕ → ℕ)
    (hσ : ∀ i < t ^ a, t ^ a * ((wordsOf (zt t a * K + zt t a - 1)).filter
      (fun y => ordered y && decide (σ y % t ^ a = i))).length =
      ((wordsOf (zt t a * K + zt t a - 1)).filter ordered).length) (i : ℕ) (hi : i < t ^ a) :
    t ^ a * ((CA.E (zt t a * K + zt t a - 1)).filter (fun x => CA.s (zt t a) K (t ^ a) σ x = i)).length =
      (CA.E (zt t a * K + zt t a - 1)).length :=
  equi_good (zt t a) K (t ^ a) (pow_pos (by rcases ht with rfl | rfl | rfl <;> norm_num) _) (good_pow t a K ht ha)
    σ hσ i hi

theorem equi_T (t a K : ℕ) (h : Adm t a K) (σ : List ℕ → ℕ)
    (hσ : ∀ i < t ^ a, t ^ a * ((wordsOf (zt t a * K + zt t a - 1)).filter
      (fun y => ordered y && decide (σ y % t ^ a = i))).length =
      ((wordsOf (zt t a * K + zt t a - 1)).filter ordered).length) (i : ℕ) (hi : i < t ^ a) :
    t ^ a * ((CA.E (zt t a * K + zt t a - 1)).filter (fun x => CA.s (zt t a) K (t ^ a) σ x = i)).length =
      (CA.E (zt t a * K + zt t a - 1)).length :=
  equi_good (zt t a) K (t ^ a) (pow_pos (by rcases h.1 with rfl | rfl | rfl <;> norm_num) _) (good_T t a K h) σ hσ i hi

/-- **Con una statistica sulle partizioni**: `σ = F ∘ Ψ` mod `T`, `F` equidistribuita sulle partizioni di `n`. -/
theorem equi_parts (t a K : ℕ) (h : Adm t a K) (F : Multiset ℕ → ℤ)
    (hF : ∀ i < t ^ a, t ^ a * (Finset.univ.filter (fun π : Nat.Partition (zt t a * K + zt t a - 1) =>
      (F π.parts % (t ^ a : ℕ)).toNat = i)).card = Fintype.card (Nat.Partition (zt t a * K + zt t a - 1)))
    (i : ℕ) (hi : i < t ^ a) :
    t ^ a * ((CA.E (zt t a * K + zt t a - 1)).filter
      (fun x => CA.s (zt t a) K (t ^ a) (CA.sigW F (t ^ a)) x = i)).length = (CA.E (zt t a * K + zt t a - 1)).length := by
  have hT : 0 < t ^ a := pow_pos (by rcases h.1 with rfl | rfl | rfl <;> norm_num) _
  exact equi_T t a K h _ (fun j hj => CA.sig_words F _ _ hT hF j hj) i hi

/-! ### Il ritorno -/

/-- **TR (C)**: una statistica `r` sulle non ordinate, valida cella per cella (ogni residuo al più `|C|/T` volte fra
le non ordinate della cella), si completa sulle ordinate con `sA (!ordered) r`, e vale l'identità dei conteggi. -/
theorem converse_good (z K T : ℕ) (hT : 0 < T) (hk : CA.Good z K T) (r : List ℕ → ℕ)
    (hr : ValidA (wordsOf (z * K + z - 1)) (CA.cell z K) T (fun y => !ordered y) r) (i : ℕ) (hi : i < T) :
    T * (((CA.E (z * K + z - 1)).filter (fun y => decide (r y % T = i))).length +
      ((wordsOf (z * K + z - 1)).filter (fun x => ordered x &&
        decide (sA (CA.cell z K) T (fun y => !ordered y) r x = i))).length) = Nat.fib (z * K + z - 1 + 1) := by
  have h := transfer (CA.cell z K) T hT (fun y => !ordered y) r _ (wordsOf_nodup _) (cells_CA z K T hk) hr i hi
  simp only [Bool.not_not] at h
  rw [filter_E, wordsOf_length] at h
  exact h

/-- Andata e ritorno: `s_σ` è valida per le non ordinate, e completandola si ritrova in ogni cella il multinsieme dei
valori di `σ` sulle ordinate. -/
theorem roundtrip_T (t a K : ℕ) (h : Adm t a K) (σ : List ℕ → ℕ) (x : List ℕ)
    (hx : x ∈ wordsOf (zt t a * K + zt t a - 1)) (i : ℕ) (hi : i < t ^ a) :
    ValidA (wordsOf (zt t a * K + zt t a - 1)) (CA.cell (zt t a) K) (t ^ a) (fun y => !ordered y)
        (CA.s (zt t a) K (t ^ a) σ) ∧
      (valsA (t ^ a) ordered (sA (CA.cell (zt t a) K) (t ^ a) (fun y => !ordered y) (CA.s (zt t a) K (t ^ a) σ))
        (CA.cell (zt t a) K x)).count i = (valsA (t ^ a) ordered σ (CA.cell (zt t a) K x)).count i := by
  have hT : 0 < t ^ a := pow_pos (by rcases h.1 with rfl | rfl | rfl <;> norm_num) _
  have hk := good_T t a K h
  exact ⟨valid_sA _ _ hT _ _ _ (cells_CA _ _ _ hk) (valid_CA _ _ _ hk σ),
    roundtrip _ _ hT _ _ _ (cells_CA _ _ _ hk) (valid_CA _ _ _ hk σ) x hx i hi⟩

/-! ### Perché `T = 5` richiede una `σ` specifica, e il Teorema CC come corollario -/

/-- **Proposizione C5** (istanza `K = 2`, `n = 14`): la cella di `1^14` di periodo 5 ha 25 membri e 9 ordinate. -/
theorem c5_cell : (CA.cell 5 2 (List.replicate 14 1)).length = 25 ∧
    CA.nOrd (CA.cell 5 2 (List.replicate 14 1)) = 9 := by decide +kernel

/-- Quindi per `T = 5` la forma "per ogni `σ`" è falsa (con `σ` costante una classe ha 9 > 25/5 membri). -/
theorem c5_not_all : ¬ ∀ σ, ValidA (wordsOf (5 * 2 + 5 - 1)) (CA.cell 5 2) 5 ordered σ := by
  intro h
  have hx : List.replicate 14 1 ∈ wordsOf (5 * 2 + 5 - 1) := by decide +kernel
  have := (valid_all_iff _ _ 5 (by norm_num)).mp h _ hx
  rw [c5_cell.1, c5_cell.2] at this
  omega

/-- Il valore del rank modulo 5 come statistica naturale. -/
def rk5 (y : List ℕ) : ℕ := ((rk y) % 5).toNat

theorem rk5_lt (y : List ℕ) : rk5 y < 5 := by
  unfold rk5
  have h1 := Int.emod_nonneg (rk y) (by norm_num : (5 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos (rk y) (by norm_num : (0 : ℤ) < 5)
  omega

theorem vals_cc (C : List (List ℕ × List ℕ)) : Crank.vals C = valsA 5 ordered rk5 C := by
  unfold Crank.vals valsA
  apply List.map_congr_left
  intro km _
  rw [Nat.mod_eq_of_lt (rk5_lt _)]; rfl

/-- La statistica `s` del Teorema CC è il completamento astratto sulle celle con fusioni. -/
theorem s_cc (k : ℕ) : Crank.s k = sA (Crank.cell k) 5 ordered rk5 := by
  funext x
  simp only [Crank.s, sA, Crank.comp, compA, vals_cc]
  rfl

theorem cells_CC (k : ℕ) (hk : Crank.Good k) : Cells (wordsOf (5 * k + 4)) (Crank.cell k) 5 where
  self x hx := (hk x hx).1.1
  nodup x hx := (hk x hx).1.2.1
  closed x hx := (hk x hx).1.2.2
  dvd x _ := Crank.cell_len' k x

theorem valid_CC (k : ℕ) (hk : Crank.Good k) : ValidA (wordsOf (5 * k + 4)) (Crank.cell k) 5 ordered rk5 := by
  intro x hx i hi
  have hv := (hk x hx).2
  unfold Crank.valid at hv
  rw [List.all_eq_true] at hv
  have := of_decide_eq_true (hv i (List.mem_range.mpr hi))
  rw [vals_cc] at this
  have h5 := Nat.mul_div_le (Crank.cell k x).length 5
  calc 5 * _ ≤ 5 * ((Crank.cell k x).length / 5) := Nat.mul_le_mul_left 5 this
    _ ≤ _ := h5

/-- **Teorema CC come corollario** di TR (A): `5·(#{ordinate di rank ≡ i} + #{x ∈ E : s x = i}) = F(5k+5)`. -/
theorem cc_transfer (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i < 5) :
    5 * (((wordsOf (5 * k + 4)).filter (fun y => ordered y && decide (rk5 y % 5 = i))).length +
      ((Crank.E k).filter (fun x => Crank.s k x = i)).length) = Nat.fib (5 * k + 5) := by
  have h := transfer (Crank.cell k) 5 (by norm_num) ordered rk5 _ (wordsOf_nodup _)
    (cells_CC k (Crank.good k hk)) (valid_CC k (Crank.good k hk)) i hi
  rw [wordsOf_length, ← s_cc] at h
  have e : (wordsOf (5 * k + 4)).filter (fun x => !ordered x && decide (Crank.s k x = i)) =
      (Crank.E k).filter (fun x => Crank.s k x = i) := by
    unfold Crank.E; rw [List.filter_filter]
    apply List.filter_congr; intro w _; exact Bool.and_comm _ _
  rw [e] at h
  exact h

/-- **Teorema CC** dal trasferimento più Atkin–Swinnerton-Dyer: le cinque classi di `s` su `E_{5k+4}` si equivalgono. -/
theorem cc_from_transfer (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i < 5) :
    5 * ((Crank.E k).filter (fun x => Crank.s k x = i)).length = (Crank.E k).length := by
  have h := cc_transfer k hk i hi
  have hasd := Crank.asd_words (5 * k + 4) (by omega) i hi
  have hE := Crank.E_len k
  rw [wordsOf_length, show 5 * k + 4 + 1 = 5 * k + 5 by ring] at hE
  have e : (wordsOf (5 * k + 4)).filter (fun y => ordered y && decide (rk5 y % 5 = i)) =
      (wordsOf (5 * k + 4)).filter (fun w => ordered w && decide ((rk w % 5).toNat = i)) := by
    apply List.filter_congr; intro w _
    rw [Nat.mod_eq_of_lt (rk5_lt w)]; rfl
  rw [e, Nat.mul_add] at h
  omega

/-- **Teorema CA come istanza** (`t = 7`, `n = 56k + 47`, crank di Andrews–Garvan): (A) più la validità di CA. -/
theorem ca7_from_transfer (k : ℕ) (i : ℕ) (hi : i < 7) :
    7 * ((CA.E (56 * k + 47)).filter (fun x => CA.s 8 (7 * k + 5) 7 (CA.crankW 7) x = i)).length =
      (CA.E (56 * k + 47)).length := by
  have hn : 8 * (7 * k + 5) + 8 - 1 = 56 * k + 47 := by omega
  have hs : ∀ j < 7, 7 * ((wordsOf (56 * k + 47)).filter
      (fun y => ordered y && decide (CA.crankW 7 y % 7 = j))).length = ((wordsOf (56 * k + 47)).filter ordered).length :=
    fun j hj => CA.sig_words CA.crankM _ 7 (by norm_num) (fun i' hi' => CA.andrews_garvan_7 _ (by omega) i' hi') j hj
  rw [← hn] at hs
  have h := equi_good 8 (7 * k + 5) 7 (by norm_num) (CA.good7 _ (by omega)) (CA.crankW 7) hs i hi
  rwa [hn] at h

/-- **Teorema CA come istanza** (`t = 11`, `n = 110k + 39`). -/
theorem ca11_from_transfer (k : ℕ) (i : ℕ) (hi : i < 11) :
    11 * ((CA.E (110 * k + 39)).filter (fun x => CA.s 10 (11 * k + 3) 11 (CA.crankW 11) x = i)).length =
      (CA.E (110 * k + 39)).length := by
  have hn : 10 * (11 * k + 3) + 10 - 1 = 110 * k + 39 := by omega
  have hs : ∀ j < 11, 11 * ((wordsOf (110 * k + 39)).filter
      (fun y => ordered y && decide (CA.crankW 11 y % 11 = j))).length = ((wordsOf (110 * k + 39)).filter ordered).length :=
    fun j hj => CA.sig_words CA.crankM _ 11 (by norm_num) (fun i' hi' => CA.andrews_garvan_11 _ (by omega) i' hi') j hj
  rw [← hn] at hs
  have h := equi_good 10 (11 * k + 3) 11 (by norm_num) (CA.good11 _ (by omega)) (CA.crankW 11) hs i hi
  rwa [hn] at h

/-- **(C) per le celle di CC** (`T = 5`): una statistica `r` sulle non ordinate, valida cella per cella, si completa
sulle ordinate e vale l'identità dei conteggi. Il viceversa non chiede l'agnosticità. -/
theorem converse_cc (k : ℕ) (hk : 1 ≤ k) (r : List ℕ → ℕ)
    (hr : ValidA (wordsOf (5 * k + 4)) (Crank.cell k) 5 (fun y => !ordered y) r) (i : ℕ) (hi : i < 5) :
    5 * (((Crank.E k).filter (fun y => decide (r y % 5 = i))).length +
      ((wordsOf (5 * k + 4)).filter (fun x => ordered x &&
        decide (sA (Crank.cell k) 5 (fun y => !ordered y) r x = i))).length) = Nat.fib (5 * k + 5) := by
  have h := transfer (Crank.cell k) 5 (by norm_num) (fun y => !ordered y) r _ (wordsOf_nodup _)
    (cells_CC k (Crank.good k hk)) hr i hi
  simp only [Bool.not_not] at h
  have e : (wordsOf (5 * k + 4)).filter (fun x => !ordered x && decide (r x % 5 = i)) =
      (Crank.E k).filter (fun x => decide (r x % 5 = i)) := by
    unfold Crank.E; rw [List.filter_filter]
    apply List.filter_congr; intro w _; exact Bool.and_comm _ _
  rw [e, wordsOf_length] at h
  exact h

end Crank.TR
