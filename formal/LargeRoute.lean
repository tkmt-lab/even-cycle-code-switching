import Moves
import Capacity
import Signatures

namespace R096.LargeRoute

theorem largePath (m : Nat) (hm : 9 ≤ m) : Path m (candidate m) (2*m) (s m) := by
  have hk : candidate m = 4 := by
    simp [candidate, show m ≠ 3 by omega, show ¬ m ≤ 8 by omega]
  obtain ⟨start, finish, moves⟩ := endpointsMoves m hm
  rw [hk]
  exact {
    start := start
    finish := finish
    states := fun t => ⟨identifiesAt m hm t, capacity m hm t⟩
    moves := moves
  }

theorem largeRoute (m : Nat) (hm : 9 ≤ m) : Route m (candidate m) (2*m) :=
  ⟨s m, largePath m hm⟩

end R096.LargeRoute
