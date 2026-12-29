import L15.Cert5N124
/-! # L15 at n = 124 from the certificates

Level 5 (`rel124`, `cert124`), cover and lines (`cov124`, `lines124`) are proved; what remains is the level-25 DFT of
each line (`cert25line`, one table of 5^12 per line) and the exact counts of the listed level-25 zeros (`cntOK`). -/
namespace L15

theorem L15_124 (Z25 : List (ℕ × ℕ)) (h25 : ∀ i < Ls124.size, cert25line 124 (Ls124.getD i []) (dds124.getD i []) i Z25 = true)
    (hcnt : cntOK 124 (Z25.map (candOf Ls124 dds124)).toArray = true) (a : Fin 15 → ℤ) (k : ℤ) :
    ¬ Equi (fun l => sa a l + k) (Pn 124) :=
  L15_of_certs 124 Z124 Ls124 jss124 dds124 Ms124 Z25 rel124 cert124 cov124 lines124 h25 hcnt a k

end L15
