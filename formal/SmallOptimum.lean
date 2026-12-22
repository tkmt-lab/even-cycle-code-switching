import SmallLower
import SmallRoute

namespace R096

/-- On each labelled cycle C8 through C16, the minimum peak is attained
    in exactly the least possible number of moves at that peak. -/
theorem small_optimum (m : Nat) (lo : 4 ≤ m) (hi : m ≤ 8) :
    Optimum m (candidate m) (2 * m) := by
  refine ⟨small_route m lo hi, ?_, ?_⟩
  · intro k n route
    exact Nat.le_of_not_gt (fun below => _root_.small_lower m lo hi k n below route)
  · intro n route
    obtain ⟨_, path⟩ := route
    exact length_lower path

end R096

#check R096.small_optimum
#print axioms R096.small_optimum
example : R096.Optimum 4 3 8 := R096.small_optimum 4 (by decide) (by decide)
example : R096.Optimum 8 3 16 := R096.small_optimum 8 (by decide) (by decide)
