/-
Teorema CC (preprint §4): definizioni eseguibili.
Parole = liste di lettere 1 e 2 (come `ℕ`), in ordine lessicografico con 1 < 2.
-/
import Mathlib

namespace Crank

/-- Le parole di somma `n`, in ordine lessicografico (1 < 2). -/
def wordsOf : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[1]]
  | (n + 2) => (wordsOf (n + 1)).map (1 :: ·) ++ (wordsOf n).map (2 :: ·)

/-- `code w = (a, τ)`: gli 1 iniziali e le code dei 2. -/
def code : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | (x :: w) => if x = 2 then (0, (code w).1 :: (code w).2) else ((code w).1 + 1, (code w).2)

/-- Successione non decrescente. -/
def nondecr : List ℕ → Bool
  | a :: b :: l => decide (a ≤ b) && nondecr (b :: l)
  | _ => true

/-- Parola ordinata: code non decrescenti. -/
def ordered (w : List ℕ) : Bool := nondecr (code w).2

/-- Rank di Dyson di `Ψ(w)` per una parola ordinata, come intero. -/
def rk (w : List ℕ) : ℤ :=
  match (code w).2.getLast? with
  | none => 1 - (w.sum : ℤ)
  | some t => (t : ℤ) + 2 - ((code w).1 : ℤ) - ((code w).2.length : ℤ)

/-- Somme prefisse (i tagli). -/
def cuts (w : List ℕ) : List ℕ := w.scanl (· + ·) 0

/-- I riempimenti di un blocco: le parole di somma 4, indici 0..4 (1111, 112, 121, 211, 22). -/
def fills : List (List ℕ) := wordsOf 4

/-- Blocchi liberi di una parola di somma `5k+4`. -/
def free (k : ℕ) (w : List ℕ) : List ℕ :=
  (List.range (k + 1)).filter (fun j => decide (5 * j ∈ cuts w ∧ 5 * j + 4 ∈ cuts w))

/-- Spezza `w` dopo la cella `c` (se `c` è un taglio). -/
def takeSum (c : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | (x :: w) => if c = 0 then ([], x :: w) else
      let pr := takeSum (c - x) w
      (x :: pr.1, pr.2)

/-- Rifà il blocco `j` (libero) con il riempimento `f`. -/
def refill (w : List ℕ) (j : ℕ) (f : List ℕ) : List ℕ :=
  let a := takeSum (5 * j) w
  let b := takeSum 4 a.2
  a.1 ++ f ++ b.2

/-- G = {L, R}. -/
def blocksG (k : ℕ) (w : List ℕ) : List ℕ :=
  let F := free k w
  match F.head?, F.getLast? with
  | some l, some r => if l = r then [l] else [l, r]
  | _, _ => []

/-- Il rappresentante della cella: i blocchi di G rifatti con 1111. -/
def base (k : ℕ) (w : List ℕ) : List ℕ :=
  (blocksG k w).foldl (fun v j => refill v j [1, 1, 1, 1]) w

/-- Indice di un riempimento. -/
def fidx (f : List ℕ) : ℕ := fills.idxOf f

/-- Membri della cella non fusa, con chiave. -/
def members (k : ℕ) (w : List ℕ) : List (List ℕ × List ℕ) :=
  match blocksG k w with
  | [l] => fills.map (fun f => ([fidx f], refill w l f))
  | [l, r] => fills.flatMap fun f => fills.map fun g => ([fidx f, fidx g], refill (refill w l f) r g)
  | _ => []

def rep (x : List ℕ) (m : ℕ) : List ℕ := (List.range m).flatMap (fun _ => x)

/-- Le coppie di rappresentanti fusi (preprint §4.1, «Fusioni»). -/
def fusions (k : ℕ) : List (List ℕ × List ℕ) :=
  if k = 1 then [([1, 1, 1, 1, 2, 1, 1, 1], [2, 1, 2, 1, 1, 1, 1])]
  else if 2 ≤ k then
    [(([] : List ℕ), 0), ([1, 1, 1, 2], 1), ([1, 2, 2], 1)].map fun PL =>
      (PL.1 ++ [1, 1, 1, 1] ++ rep [2, 1, 1, 1] (k - PL.2),
       PL.1 ++ [1, 1, 1, 1] ++ [2, 2, 1] ++ rep [2, 1, 1, 1] (k - PL.2 - 1))
  else []

/-- La cella di `w`, fusa se serve, con le chiavi (0, f) e (1, f). -/
def cell (k : ℕ) (w : List ℕ) : List (List ℕ × List ℕ) :=
  let b := base k w
  match (fusions k).find? (fun pq => pq.1 = b ∨ pq.2 = b) with
  | some (p, q) => (members k p).map (fun km => (0 :: km.1, km.2)) ++
      (members k q).map (fun km => (1 :: km.1, km.2))
  | none => members k w

/-- I residui del rank delle ordinate della cella. -/
def vals (C : List (List ℕ × List ℕ)) : List ℕ :=
  (C.filter (fun km => ordered km.2)).map (fun km => ((rk km.2) % 5).toNat)

/-- Il multinsieme complementare, ordinato. -/
def comp (C : List (List ℕ × List ℕ)) : List ℕ :=
  (List.range 5).flatMap (fun i => List.replicate (C.length / 5 - (vals C).count i) i)

/-- Validità: ogni residuo compare al più `m` volte fra le ordinate. -/
def valid (C : List (List ℕ × List ℕ)) : Bool :=
  (List.range 5).all (fun i => decide ((vals C).count i ≤ C.length / 5))

/-- Ordine lessicografico sulle chiavi. -/
def keyLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => if a < b then true else if a = b then keyLe u v else false

/-- Le parole non ordinate della cella in ordine crescente di chiave. -/
def nonOrd (C : List (List ℕ × List ℕ)) : List (List ℕ) :=
  ((C.filter (fun km => !ordered km.2)).mergeSort (fun a b => keyLe a.1 b.1)).map (·.2)

/-- La statistica `s` del Teorema CC. -/
def s (k : ℕ) (x : List ℕ) : ℕ :=
  let C := cell k x
  (comp C).getD ((nonOrd C).idxOf x) 0

/-- Le parole escluse `E_{5k+4}`. -/
def E (k : ℕ) : List (List ℕ) := (wordsOf (5 * k + 4)).filter (fun w => !ordered w)

/-- Le classi di `s` su `E_{5k+4}`. -/
def classes (k : ℕ) : List ℕ :=
  (List.range 5).map (fun i => ((E k).filter (fun x => s k x = i)).length)

/-- Tutte le celle sono valide. -/
def allValid (k : ℕ) : Bool := (wordsOf (5 * k + 4)).all (fun w => valid (cell k w))

end Crank
