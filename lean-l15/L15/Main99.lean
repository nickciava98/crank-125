import L15.Cert5N99
/-! # L15 at n = 99 from the certificates

Level 5 (`rel99`, `cert99`), cover and lines (`cov99`, `lines99`) are proved; what remains is the level-25 DFT of
each line (`cert25line`, one table of 5^12 per line) and the exact counts of the listed level-25 zeros (`cntOK`). -/
namespace L15

theorem L15_99 (Z25 : List (ℕ × ℕ)) (h25 : ∀ i < Ls99.size, cert25line 99 (Ls99.getD i []) (dds99.getD i []) i Z25 = true)
    (hcnt : cntOK 99 (Z25.map (candOf Ls99 dds99)).toArray = true) (a : Fin 15 → ℤ) (k : ℤ) :
    ¬ Equi (fun l => sa a l + k) (Pn 99) :=
  L15_of_certs 99 Z99 Ls99 jss99 dds99 Ms99 Z25 rel99 cert99 cov99 lines99 h25 hcnt a k

end L15
