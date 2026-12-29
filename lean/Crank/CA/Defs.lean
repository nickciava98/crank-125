import Crank.Asd
/-!
**Teorema CA** (ramo C §11, `scripts/a05_DEFINIZIONI_CA.md`): definizioni eseguibili, periodo `z` qualunque.
`n = zK + z − 1`; blocchi `B_j` = celle `zj+1 … zj+z−1`; se `L = R` anche i segmenti `g_L` e `h_1`, `h_2`.
Un pezzo è una coppia (taglio iniziale assoluto, somma).
-/
namespace Crank.CA
open Crank

/-- Blocchi liberi di periodo `z`. -/
def free (z K : ℕ) (w : List ℕ) : List ℕ :=
  (List.range (K + 1)).filter (fun j => decide (z * j ∈ cuts w ∧ z * j + (z - 1) ∈ cuts w))

/-- I pezzi di una cella a un blocco `L` (segmenti compresi). -/
def pieces1 (z K L : ℕ) : List (ℕ × ℕ) :=
  (if 1 ≤ L then [(z * (L - 1), z - 2)] else []) ++ [(z * L, z - 1)] ++
    (if L + 1 ≤ K then [(z * (L + 1) + 1, z - 2)] else []) ++
    (if L + 2 ≤ K then [(z * (L + 2) + 1, z - 2)] else [])

/-- I pezzi di `w`, in ordine di posizione. -/
def pieces (z K : ℕ) (w : List ℕ) : List (ℕ × ℕ) :=
  match (free z K w).head?, (free z K w).getLast? with
  | some L, some R => if L = R then pieces1 z K L else [(z * L, z - 1), (z * R, z - 1)]
  | _, _ => []

/-- Tutte le sostituzioni dei pezzi; `w` è il resto della parola dal taglio assoluto `off`. La chiave è la tupla
degli indici dei riempimenti (ordine lessicografico, `wordsOf` è in ordine lessicografico). -/
def subst (off : ℕ) (w : List ℕ) : List (ℕ × ℕ) → List (List ℕ × List ℕ)
  | [] => [([], w)]
  | (c, s) :: ps =>
    let a := takeSum (c - off) w
    let b := takeSum s a.2
    ((wordsOf s).zipIdx).flatMap fun fi =>
      (subst (c + s) b.2 ps).map fun kv => (fi.2 :: kv.1, a.1 ++ fi.1 ++ kv.2)

/-- La cella di `w`, con le chiavi. -/
def cell (z K : ℕ) (w : List ℕ) : List (List ℕ × List ℕ) := subst 0 w (pieces z K w)

/-- Numero di parole ordinate della cella. -/
def nOrd (C : List (List ℕ × List ℕ)) : ℕ := (C.filter (fun km => ordered km.2)).length

/-- I residui di `σ` sulle ordinate della cella. -/
def vals (t : ℕ) (σ : List ℕ → ℕ) (C : List (List ℕ × List ℕ)) : List ℕ :=
  (C.filter (fun km => ordered km.2)).map (fun km => σ km.2 % t)

/-- Il multinsieme complementare, ordinato. -/
def comp (t : ℕ) (σ : List ℕ → ℕ) (C : List (List ℕ × List ℕ)) : List ℕ :=
  (List.range t).flatMap (fun i => List.replicate (C.length / t - (vals t σ C).count i) i)

/-- La statistica `s_σ` del Teorema CA. -/
def s (z K t : ℕ) (σ : List ℕ → ℕ) (x : List ℕ) : ℕ :=
  let C := cell z K x
  (comp t σ C).getD ((nonOrd C).idxOf x) 0

/-- Le parole escluse `E_n`. -/
def E (n : ℕ) : List (List ℕ) := (wordsOf n).filter (fun w => !ordered w)

/-- Crank di Andrews–Garvan di un multinsieme di parti. -/
def crankM (m : Multiset ℕ) : ℤ :=
  if m.count 1 = 0 then (m.sup : ℤ)
  else ((m.filter (fun x => m.count 1 < x)).card : ℤ) - (m.count 1 : ℤ)

/-- Crank di Andrews–Garvan di una partizione. -/
def agCrank {n : ℕ} (π : Nat.Partition n) : ℤ := crankM π.parts

/-- `σ` = crank di `Ψ(w)` mod `t`. -/
def crankW (t : ℕ) (w : List ℕ) : ℕ := ((crankM (psParts w)) % (t : ℤ)).toNat

/-- Le classi di `s_σ` su `E_n`. -/
def classes (z K t : ℕ) (σ : List ℕ → ℕ) : List ℕ :=
  (List.range t).map (fun i => ((E (z * K + z - 1)).filter (fun x => s z K t σ x = i)).length)

/-- Ogni cella di `W_n` ha al più `|C|/t` ordinate. -/
def allValid (z K t : ℕ) : Bool :=
  (wordsOf (z * K + z - 1)).all (fun w => decide (t * nOrd (cell z K w) ≤ (cell z K w).length))

end Crank.CA
