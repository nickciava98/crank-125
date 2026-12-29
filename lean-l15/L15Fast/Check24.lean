import L15Fast.Stats
/-! Cross-check against the C dump: a hash of the stats mod 125 over all partitions, in generation order. -/
namespace L15
def md125 (x : Int) : Nat := (x % 125).toNat
def hashLeaf (s : St) (ys : List Nat) (acc : Nat) : Nat :=
  (vec s ys).foldl (fun a x => (a * 131 + md125 x) % 1000000007) acc
def hashN (n : Nat) : Nat := foldGen step hashLeaf n n n st0 [] 0
end L15
