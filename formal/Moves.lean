import LargeSchedule
import MovesTimes
import MovesDist

namespace R096.LargeRoute

private theorem timeBounds {m : Nat} (hm : 9 ≤ m) (i : Fin m) :
    (0 < oddTime i.val ∧ oddTime i.val ≤ 2*m) ∧
    (0 < evenTime m i.val ∧ evenTime m i.val ≤ 2*m) := by
  have hi := i.isLt
  constructor
  · unfold oddTime
    split <;> omega
  · unfold evenTime
    split <;> (repeat' split) <;> omega

/-- On the specified large-cycle schedule the endpoints are the alternating
codes, and each of its 2*m steps has symmetric-difference size one. -/
theorem endpointsMoves (m : Nat) (hm : 9 ≤ m) :
    s m 0 = E m ∧ s m (2*m) = O m ∧
    ∀ t : Fin (2*m), Move (s m t.val) (s m (t.val+1)) := by
  refine ⟨?_, ?_, fun t => MovesDist.ofUniqueFlip (MovesTimes.uniqueFlip hm t)⟩
  · funext ⟨i, b⟩
    obtain ⟨⟨ho, _⟩, ⟨he, _⟩⟩ := timeBounds hm i
    cases b <;> simp [s, E, he, Nat.not_le_of_gt ho]
  · funext ⟨i, b⟩
    obtain ⟨⟨_, ho⟩, ⟨_, he⟩⟩ := timeBounds hm i
    cases b <;> simp [s, O, ho, Nat.not_lt_of_ge he]

end R096.LargeRoute
