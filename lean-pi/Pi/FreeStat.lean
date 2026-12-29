import Pi.Free
import Pi.OrbitStat
/-! # The statistic of Lemma `lem:free` on `X S`

Remark `rem:C125rule`, part `5 ∤ w`, at least two part sizes: `T(λ) = −r mod 5`, where `σ₁^r(T)` is the smallest of
the five tuples `σ₁^i(T)`, tuples being compared component by component from `T_0`, each component as a
non-increasing sequence of parts, lexicographically (`key`). With `OrbitStat` and Lemma `lem:free` (`Free.sigma_mem`,
`sigma_pow_five`, `sigma_pow_ne`) the five fibres of this statistic on `X S` are in bijection (`freeFibreEquiv`). -/
namespace Free

open Finset

/-- The parts of the component `i` of `T` (part sizes in `S`). -/
def parts (S : Finset ℕ) (T : Tup) (i : ZMod 5) : Multiset ℕ := ∑ n ∈ S, Multiset.replicate (T n i) n

/-- The component `i` as a non-increasing list of parts. -/
def compList (S : Finset ℕ) (T : Tup) (i : ZMod 5) : List ℕ := (parts S T i).sort (· ≥ ·)

/-- The article's key: the five components from `T_0`, each a non-increasing list (lexicographic order). -/
def key (S : Finset ℕ) (T : Tup) : List (List ℕ) := List.ofFn (n := 5) (fun i => compList S T i)

lemma count_parts (S : Finset ℕ) (T : Tup) (i : ZMod 5) {n : ℕ} (hn : n ∈ S) : (parts S T i).count n = T n i := by
  rw [parts, Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  rw [sum_ite_eq' S n]
  simp [hn]

lemma key_injOn (S : Finset ℕ) : Set.InjOn (key S) (X S) := by
  intro T hT T' hT' h
  have hc := congrFun (List.ofFn_injective h)
  have hp : ∀ i : ZMod 5, parts S T i = parts S T' i := by
    intro i
    have e : compList S T i = compList S T' i := hc i
    unfold compList at e
    rw [← Multiset.sort_eq (parts S T i) (· ≥ ·), ← Multiset.sort_eq (parts S T' i) (· ≥ ·), e]
  funext n i
  by_cases hn : n ∈ S
  · rw [← count_parts S T i hn, ← count_parts S T' i hn, hp]
  · have h1 : T n = 0 := by by_contra h0; exact hn ((hT.1 n).1 h0)
    have h2 : T' n = 0 := by by_contra h0; exact hn ((hT'.1 n).1 h0)
    rw [h1, h2]

lemma sigma_iter_mem {S : Finset ℕ} (hS : S.Nonempty) {T : Tup} (hT : T ∈ X S) (r : ℕ) :
    (sigma S (S.min' hS))^[r] T ∈ X S := by
  induction r with
  | zero => exact hT
  | succ r ih => rw [Function.iterate_succ_apply']; exact sigma_mem hS ih

/-- Lemma `lem:free` in the form required by `OrbitStat`. -/
theorem free_sigma {S : Finset ℕ} (hS : S.Nonempty) : OrbitStat.Free (sigma S (S.min' hS)) (key S) (X S) where
  maps _ hT := sigma_mem hS hT
  five _ hT := sigma_pow_five hS hT
  free _ hT r h0 h5 := sigma_pow_ne hS hT (by omega)
  inj T hT i j h := key_injOn S (sigma_iter_mem hS hT i) (sigma_iter_mem hS hT j) h

/-- **The statistic on `X S`**: `−r`, `σ₁^r(T)` the smallest of the five tuples of the orbit. -/
noncomputable def freeStat (S : Finset ℕ) (hS : S.Nonempty) (T : Tup) : ZMod 5 :=
  OrbitStat.orbStat (sigma S (S.min' hS)) (key S) T

theorem freeStat_sigma {S : Finset ℕ} (hS : S.Nonempty) {T : Tup} (hT : T ∈ X S) :
    freeStat S hS (sigma S (S.min' hS) T) = freeStat S hS T + 1 :=
  OrbitStat.orbStat_f (free_sigma hS) hT

/-- **The five fibres of the statistic on `X S` are in bijection.** -/
noncomputable def freeFibreEquiv {S : Finset ℕ} (hS : S.Nonempty) (v w : ZMod 5) :
    {T : Tup // T ∈ X S ∧ freeStat S hS T = v} ≃ {T : Tup // T ∈ X S ∧ freeStat S hS T = w} :=
  OrbitStat.fibreEquiv (free_sigma hS) v w

end Free
