import SmallOptimum
import LargeRoute

namespace R096.OptimumUpper

theorem six : Optimum 3 (candidate 3) (2 * 3) :=
  R096.six_optimum

theorem small (m : Nat) (lo : 4 ≤ m) (hi : m ≤ 8) :
    Optimum m (candidate m) (2 * m) :=
  R096.small_optimum m lo hi

theorem large_attains (m : Nat) (hm : 9 ≤ m) : Route m (candidate m) (2 * m) :=
  R096.LargeRoute.largeRoute m hm

-- Keep the same range parameter as large_attains. Endpoint distance applies at every m.
set_option linter.unusedVariables false in
theorem large_length (m : Nat) (hm : 9 ≤ m) :
    ∀ n, Route m (candidate m) n → 2 * m ≤ n := by
  rintro n ⟨_, path⟩
  exact R096.length_lower path

theorem large_budget (m : Nat) (hm : 9 ≤ m) : candidate m = 4 := by
  simp [candidate, show m ≠ 3 by omega, show ¬ m ≤ 8 by omega]

end R096.OptimumUpper
