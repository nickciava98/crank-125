import L15Fast
open L15
/-! Riga 12, RN-002: ℓ(κ) (coordinata 14 di `S`) e le cariche c₀..c₃ (10..13) per ogni partizione di n ≤ 25. -/
#eval do
  let mut out := ""
  for n in [1:26] do
    for l in gen n n n do
      let v := S l
      out := out ++ s!"{l}|{v.getD 10 0},{v.getD 11 0},{v.getD 12 0},{v.getD 13 0},{v.getD 14 0}\n"
  IO.FS.writeFile "../../scripts/k77/lkappa_lean.txt" out
