import ThreeHoleStatic
import ThreeHoleLift
import Attack

open R096

namespace R096.RoundTwo

theorem pathLowerBound {m k n : Nat} {s : Nat → Code m}
    (hm : 9 ≤ m) (p : Path m k n s) : 4 ≤ k :=
  ThreeHoleLift.path_surplus_four threeHoleStatic hm p

#check @ThreeHoleLift.first_three_capacity threeHoleStatic
#check @pathLowerBound
#print axioms pathLowerBound

-- Original labels in all closed-neighbourhood signatures, in vertex order.
private def signatures {m : Nat} (s : Code m) : List (List Nat) :=
  (vertices m).map fun v => (trace s v).map label

#eval IO.println (toString (signatures ThreeHole.Attack.sensor16))
#eval IO.println (toString (signatures ThreeHole.Attack.sensor18))

end R096.RoundTwo
