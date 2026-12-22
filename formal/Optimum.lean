import Lower
import Upper

namespace R096

theorem cycleOptimum (m : Nat) (hm : 3 ≤ m) : Optimum m (candidate m) (2 * m) := by
  by_cases six : m = 3
  · subst m
    exact OptimumUpper.six
  by_cases small : m ≤ 8
  · exact OptimumUpper.small m (by omega) small
  have large : 9 ≤ m := by omega
  refine ⟨OptimumUpper.large_attains m large, ?_, OptimumUpper.large_length m large⟩
  intro k n route
  rw [OptimumUpper.large_budget m large]
  exact OptimumLower.large_peak large route

end R096
