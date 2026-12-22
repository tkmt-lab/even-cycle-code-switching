import Integrated

namespace R096.OptimumLower

theorem large_peak {m k n : Nat} (hm : 9 ≤ m) (r : R096.Route m k n) : 4 ≤ k := by
  obtain ⟨s, p⟩ := r
  exact R096.RoundTwo.pathLowerBound hm p

theorem route_length_lower {m k n : Nat} (r : R096.Route m k n) : 2 * m ≤ n := by
  obtain ⟨s, p⟩ := r
  exact R096.length_lower p

end R096.OptimumLower
