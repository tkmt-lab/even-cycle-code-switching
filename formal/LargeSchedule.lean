import Gate

namespace R096.LargeRoute

def oddTime (k : Nat) : Nat :=
  if k ≤ 2 then k + 1 else 2*k - 2

def evenTime (m k : Nat) : Nat :=
  if k = 0 then 2*m - 2
  else if k = 1 then 2*m - 1
  else if k = m - 1 then 2*m
  else 2*k + 1

def s (m t : Nat) : R096.Code m := fun v =>
  if v.2 then decide (oddTime v.1.val ≤ t)
  else decide (t < evenTime m v.1.val)

end R096.LargeRoute
