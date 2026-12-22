import Optimum

namespace R096.OptimumConsumer

theorem peak (m : Nat) (hm : 3 ≤ m) (k n : Nat) (r : Route m k n) :
    candidate m ≤ k :=
  (cycleOptimum m hm).2.1 k n r

theorem length (m : Nat) (hm : 3 ≤ m) (n : Nat) (r : Route m (candidate m) n) :
    2 * m ≤ n :=
  (cycleOptimum m hm).2.2 n r

theorem attains (m : Nat) (hm : 3 ≤ m) : Route m (candidate m) (2 * m) :=
  (cycleOptimum m hm).1

#check @R096.cycleOptimum
#check @peak
#check @length
#check @attains
#print axioms R096.cycleOptimum
#print axioms peak
#print axioms length
#print axioms attains

example : ¬ Route 9 3 20 := by
  intro r
  have h : 4 ≤ 3 := peak 9 (by decide) 3 20 r
  omega

example : Route 8 3 16 := attains 8 (by decide)
example : Route 9 4 18 := attains 9 (by decide)

end R096.OptimumConsumer
