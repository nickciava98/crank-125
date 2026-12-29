/-! # L15: weighted tables mod `Q` (the accumulation run in compiled code) -/
namespace L15

/-- Add `w` to the entry `x` of a table, mod `Q`. -/
@[inline] def bump (Q x w : Nat) (tab : Array Nat) : Array Nat := tab.modify x (fun h => (h + w) % Q)

/-- Add `w t` to the entry `x t` of the tables `t < k`. -/
@[specialize] def bumpAll (Q : Nat) (x w : Nat → Nat) (acc : Array (Array Nat)) : Nat → Array (Array Nat)
  | 0 => acc
  | t + 1 => bumpAll Q x w (acc.modify t (bump Q (x t) (w t))) t

end L15
