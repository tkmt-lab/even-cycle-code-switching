import Std

namespace R096.LargeRoute.SigGeometry

def left (n x : Nat) : Nat := if x = 0 then n - 1 else x - 1

def right (n x : Nat) : Nat := if x + 1 = n then 0 else x + 1

def Near (n x a : Nat) : Prop := a = left n x ∨ a = x ∨ a = right n x

end R096.LargeRoute.SigGeometry
