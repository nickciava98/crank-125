import Crank.CA.Good
import Crank.CA.Cert7
import Crank.CA.Cert11
/-!
**Teorema CA** (ramo C §11, preprint §4.7), formale per `t = 7` (`n = 56k + 47`) e `t = 11` (`n = 110k + 39`): ogni
cella a blocchi di `W_n` ha al più `|C|/t` parole ordinate, e con `σ` = crank di Andrews–Garvan di `Ψ(w)` mod `t`
le `t` classi di `s_σ` su `E_n` hanno la stessa taglia. Oltre agli assiomi standard: l'equidistribuzione del crank
(Andrews–Garvan, assioma) e 8 controlli `native_decide` (`Cert7`, `Cert11`).
-/
namespace Crank.CA
open Crank

/-- **Andrews–Garvan, `t = 7`** (G. E. Andrews, F. G. Garvan, *Dyson's crank of a partition*, Bull. Amer. Math. Soc.
18 (1988) 167–171, https://doi.org/10.1090/S0273-0979-1988-15637-6; F. G. Garvan, *New combinatorial
interpretations of Ramanujan's partition congruences mod 5, 7 and 11*, Trans. Amer. Math. Soc. 305 (1988) 47–77):
per `n ≡ 5 (mod 7)` le sette classi del crank modulo 7 hanno la stessa taglia. -/
axiom andrews_garvan_7 (n : ℕ) (hn : n % 7 = 5) (i : ℕ) (hi : i < 7) :
    7 * (Finset.univ.filter (fun π : Nat.Partition n => (agCrank π % 7).toNat = i)).card =
      Fintype.card (Nat.Partition n)

/-- **Andrews–Garvan, `t = 11`** (stesse fonti): per `n ≡ 6 (mod 11)` le undici classi del crank modulo 11 hanno la
stessa taglia. -/
axiom andrews_garvan_11 (n : ℕ) (hn : n % 11 = 6) (i : ℕ) (hi : i < 11) :
    11 * (Finset.univ.filter (fun π : Nat.Partition n => (agCrank π % 11).toNat = i)).card =
      Fintype.card (Nat.Partition n)

/-- `Ψ` come biiezione fra parole ordinate e partizioni, per un predicato qualunque sulle parti. -/
theorem card_words_parts (n : ℕ) (Q : Multiset ℕ → Prop) [DecidablePred Q] :
    ((wordsOf n).filter (fun w => ordered w && decide (Q (psParts w)))).length =
      (Finset.univ.filter (fun π : Nat.Partition n => Q π.parts)).card := by
  classical
  rw [← List.toFinset_card_of_nodup ((wordsOf_nodup n).filter _)]
  have hS : ∀ w ∈ ((wordsOf n).filter (fun w => ordered w && decide (Q (psParts w)))).toFinset,
      IsWord w ∧ w.sum = n ∧ ordered w = true ∧ Q (psParts w) := by
    intro w hw
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨h1, h2, h3⟩ := hw
    exact ⟨((mem_wordsOf n w).mp h1).1, ((mem_wordsOf n w).mp h1).2, h2, h3⟩
  apply Finset.card_bij (fun w hw => psi n w (hS w hw).1 (hS w hw).2.1)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hS w hw).2.2.2
  · intro w hw w' hw' h
    obtain ⟨h1, _, h3, _⟩ := hS w hw
    obtain ⟨h1', _, h3', _⟩ := hS w' hw'
    exact psParts_inj w w' h1 h1' h3 h3' (congrArg Nat.Partition.parts h)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hpsi : psi n (toWord π) (toWord_word π) (toWord_sum π) = π := Nat.Partition.ext (psParts_toWord π)
    refine ⟨toWord π, ?_, hpsi⟩
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(mem_wordsOf n _).mpr ⟨toWord_word π, toWord_sum π⟩, toWord_ordered π, by rw [psParts_toWord]; exact hπ⟩

/-- `σ_F(w) = F(Ψ(w)) mod t`, per una statistica `F` sulle parti. -/
def sigW (F : Multiset ℕ → ℤ) (t : ℕ) (w : List ℕ) : ℕ := ((F (psParts w)) % (t : ℤ)).toNat

/-- Il rank di Dyson di un multinsieme di parti (`drank π = rankM π.parts`). -/
def rankM (m : Multiset ℕ) : ℤ := (m.sup : ℤ) - (Multiset.card m : ℤ)

theorem crankW_eq (t : ℕ) : crankW t = sigW crankM t := rfl

theorem sigW_lt (F : Multiset ℕ → ℤ) (t : ℕ) (ht : 0 < t) (w : List ℕ) : sigW F t w < t := by
  unfold sigW
  have h1 := Int.emod_nonneg (F (psParts w)) (by omega : (t : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos (F (psParts w)) (by omega : (0 : ℤ) < t)
  omega

/-- Una statistica equidistribuita sulle partizioni, letta sulle parole ordinate. -/
theorem sig_words (F : Multiset ℕ → ℤ) (n t : ℕ) (ht : 0 < t)
    (hAG : ∀ i < t, t * (Finset.univ.filter (fun π : Nat.Partition n => (F π.parts % t).toNat = i)).card =
      Fintype.card (Nat.Partition n)) (i : ℕ) (hi : i < t) :
    t * ((wordsOf n).filter (fun w => ordered w && decide (sigW F t w % t = i))).length =
      ((wordsOf n).filter ordered).length := by
  have h1 := card_words_parts n (fun m => ((F m) % t).toNat = i)
  have h2 := card_words_parts n (fun _ => True)
  simp only [decide_true, Bool.and_true] at h2
  have e : (wordsOf n).filter (fun w => ordered w && decide (sigW F t w % t = i)) =
      (wordsOf n).filter (fun w => ordered w && decide (((F (psParts w)) % t).toNat = i)) := by
    apply List.filter_congr; intro w _
    rw [Nat.mod_eq_of_lt (sigW_lt F t ht w)]; rfl
  rw [e, h1, h2, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ]
  exact hAG i hi

theorem E_len' (n : ℕ) : (E n).length + ((wordsOf n).filter ordered).length = (wordsOf n).length := by
  have := List.length_eq_length_filter_add (l := wordsOf n) ordered
  unfold E; omega

theorem ca_classes (F : Multiset ℕ → ℤ) (z K t : ℕ) (ht : 0 < t) (hk : Good z K t)
    (hAG : ∀ i < t, t * (Finset.univ.filter (fun π : Nat.Partition (z * K + z - 1) =>
      (F π.parts % t).toNat = i)).card = Fintype.card (Nat.Partition (z * K + z - 1))) (i : ℕ) (hi : i < t) :
    t * ((E (z * K + z - 1)).filter (fun x => s z K t (sigW F t) x = i)).length = (E (z * K + z - 1)).length := by
  have h := ca_part2 z K t ht (sigW F t) hk i hi
  have h2 := sig_words F _ t ht hAG i hi
  have h3 := E_len' (z * K + z - 1)
  rw [Nat.mul_add] at h
  omega

theorem allValid_of_good (z K t : ℕ) (hk : Good z K t) : allValid z K t = true := by
  unfold allValid
  rw [List.all_eq_true]
  intro w hw
  exact decide_eq_true (hk w hw).2.2

theorem ca_main (F : Multiset ℕ → ℤ) (z K t : ℕ) (ht : 0 < t) (hk : Good z K t)
    (hAG : ∀ i < t, t * (Finset.univ.filter (fun π : Nat.Partition (z * K + z - 1) =>
      (F π.parts % t).toNat = i)).card = Fintype.card (Nat.Partition (z * K + z - 1))) :
    allValid z K t = true ∧ classes z K t (sigW F t) = List.replicate t ((E (z * K + z - 1)).length / t) := by
  refine ⟨allValid_of_good z K t hk, ?_⟩
  apply List.ext_getElem (by simp [classes])
  intro i h1 h2
  simp only [classes, List.length_map, List.length_range] at h1
  simp only [classes, List.getElem_map, List.getElem_range, List.getElem_replicate]
  have := ca_classes F z K t ht hk hAG i h1
  rw [← this, Nat.mul_div_cancel_left _ ht]

/-- **Atkin–Swinnerton-Dyer, `t = 7`** (stessa fonte di `Crank.atkin_swinnerton_dyer`): per `n ≡ 5 (mod 7)` le
sette classi del rank di Dyson modulo 7 hanno la stessa taglia. -/
axiom atkin_swinnerton_dyer_7 (n : ℕ) (hn : n % 7 = 5) (i : ℕ) (hi : i < 7) :
    7 * (Finset.univ.filter (fun π : Nat.Partition n => (drank π % 7).toNat = i)).card =
      Fintype.card (Nat.Partition n)

theorem nF7 : 7 ∣ (wordsOf (8 - 1)).length := by decide +kernel
theorem nF11 : 11 ∣ (wordsOf (10 - 1)).length := by decide +kernel

/-- **Teorema CA, `t = 7`** (formale): per `n = 56k + 47` (`z = 8`, `K = 7k + 5`) ogni cella è valida e le sette
classi di `s_σ` su `E_n`, con `σ` = crank di `Ψ` mod 7, valgono `|E_n|/7`. -/
theorem ca7 (k : ℕ) :
    allValid 8 (7 * k + 5) 7 = true ∧
      classes 8 (7 * k + 5) 7 (crankW 7) = List.replicate 7 ((E (56 * k + 47)).length / 7) := by
  have hn : 8 * (7 * k + 5) + 8 - 1 = 56 * k + 47 := by ring_nf; omega
  have := ca_main crankM 8 (7 * k + 5) 7 (by omega)
    (good 8 7 2 (7 * k + 5) true (by omega) nF7 (by omega) (fun _ => by omega) cert1_7 certC0_7 certC1_7 certD_7)
    (fun i hi => andrews_garvan_7 _ (by omega) i hi)
  rwa [hn] at this

/-- **Teorema CA, `t = 11`** (formale): per `n = 110k + 39` (`z = 10`, `K = 11k + 3`) ogni cella è valida e le
undici classi di `s_σ` su `E_n`, con `σ` = crank di `Ψ` mod 11, valgono `|E_n|/11`. -/
theorem ca11 (k : ℕ) :
    allValid 10 (11 * k + 3) 11 = true ∧
      classes 10 (11 * k + 3) 11 (crankW 11) = List.replicate 11 ((E (110 * k + 39)).length / 11) := by
  have hn : 10 * (11 * k + 3) + 10 - 1 = 110 * k + 39 := by ring_nf; omega
  have := ca_main crankM 10 (11 * k + 3) 11 (by omega)
    (good 10 11 1 (11 * k + 3) false (by omega) nF11 (by omega) (fun h => by simp at h) cert1_11 certC0_11 certC1_11
      certD_11)
    (fun i hi => andrews_garvan_11 _ (by omega) i hi)
  rwa [hn] at this

theorem good7 (K : ℕ) (hK : 2 ≤ K) : Good 8 K 7 :=
  good 8 7 2 K true (by omega) nF7 hK (fun _ => hK) cert1_7 certC0_7 certC1_7 certD_7

theorem good11 (K : ℕ) (hK : 1 ≤ K) : Good 10 K 11 :=
  good 10 11 1 K false (by omega) nF11 hK (fun h => by simp at h) cert1_11 certC0_11 certC1_11 certD_11

/-- **Teorema CA, parte 1** (formale): per `t = 7` e `K ≥ 2` ogni cella di `W_{8K+7}` ha al più `|C|/7` ordinate. -/
theorem ca_part1_7 (K : ℕ) (hK : 2 ≤ K) : allValid 8 K 7 = true := allValid_of_good 8 K 7 (good7 K hK)

/-- **Teorema CA, parte 1** (formale): per `t = 11` e `K ≥ 1` ogni cella di `W_{10K+9}` ha al più `|C|/11` ordinate. -/
theorem ca_part1_11 (K : ℕ) (hK : 1 ≤ K) : allValid 10 K 11 = true := allValid_of_good 10 K 11 (good11 K hK)

/-- **Teorema CA, parte 2** (formale), per ogni `σ` sulle parole: le ordinate di classe `i` più le `x ∈ E_n` con
`s_σ(x) = i` sono `|W_n|/7` (con `σ = F ∘ Ψ` è la parte 2 del §11, tramite `card_words_parts`). -/
theorem ca_part2_7 (K : ℕ) (hK : 2 ≤ K) (σ : List ℕ → ℕ) (i : ℕ) (hi : i < 7) :
    7 * (((wordsOf (8 * K + 8 - 1)).filter (fun w => ordered w && decide (σ w % 7 = i))).length +
      ((E (8 * K + 8 - 1)).filter (fun x => s 8 K 7 σ x = i)).length) = (wordsOf (8 * K + 8 - 1)).length :=
  ca_part2 8 K 7 (by omega) σ (good7 K hK) i hi

theorem ca_part2_11 (K : ℕ) (hK : 1 ≤ K) (σ : List ℕ → ℕ) (i : ℕ) (hi : i < 11) :
    11 * (((wordsOf (10 * K + 10 - 1)).filter (fun w => ordered w && decide (σ w % 11 = i))).length +
      ((E (10 * K + 10 - 1)).filter (fun x => s 10 K 11 σ x = i)).length) = (wordsOf (10 * K + 10 - 1)).length :=
  ca_part2 10 K 11 (by omega) σ (good11 K hK) i hi

/-- **Teorema CA, `t = 7`, col rank di Dyson** (formale): stesse celle, `σ` = rank di `Ψ` mod 7. -/
theorem ca7_rank (k : ℕ) :
    allValid 8 (7 * k + 5) 7 = true ∧
      classes 8 (7 * k + 5) 7 (sigW rankM 7) = List.replicate 7 ((E (56 * k + 47)).length / 7) := by
  have hn : 8 * (7 * k + 5) + 8 - 1 = 56 * k + 47 := by ring_nf; omega
  have := ca_main rankM 8 (7 * k + 5) 7 (by omega) (good7 _ (by omega))
    (fun i hi => atkin_swinnerton_dyer_7 _ (by omega) i hi)
  rwa [hn] at this

end Crank.CA
