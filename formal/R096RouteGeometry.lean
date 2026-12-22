import CyclicLabels

namespace R096.LargeRoute.SigGeometry

private theorem left_cases {n x : Nat} (hx : x < n) :
    (x = 0 ∧ left n x = n - 1) ∨ (0 < x ∧ left n x + 1 = x) := by
  unfold left
  split <;> omega

private theorem right_cases {n x : Nat} (hx : x < n) :
    (x + 1 = n ∧ right n x = 0) ∨ (x + 1 < n ∧ right n x = x + 1) := by
  unfold right
  split <;> omega

private theorem left_bound {n x : Nat} (hx : x < n) : left n x < n := by
  have := left_cases hx
  omega

private theorem right_bound {n x : Nat} (hx : x < n) : right n x < n := by
  have := right_cases hx
  omega

private def Witness (n : Nat) (A : Nat → Prop) (x y : Nat) : Prop :=
  ∃ a, a < n ∧ A a ∧ ((Near n x a ∧ ¬Near n y a) ∨ (Near n y a ∧ ¬Near n x a))

/-- When y is one or two steps after x, either of the two outer endpoints
separates the centers. They belong to opposite sides of the symmetric difference. -/
private theorem forward {n x y : Nat} (hn : 18 ≤ n) (hx : x < n) (hy : y < n)
    (hxy : y = right n x ∨ y = right n (right n x)) (A : Nat → Prop)
    (hA : A (left n x) ∨ A (right n (right n x))) : Witness n A x y := by
  have hlx := left_cases hx
  have hrx := right_cases hx
  have hrr := right_cases (right_bound hx)
  have hly := left_cases hy
  have hry := right_cases hy
  rcases hA with h | h
  · refine ⟨_, left_bound hx, h, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    unfold Near
    omega
  · refine ⟨_, right_bound (right_bound hx), h, Or.inr ⟨?_, ?_⟩⟩ <;>
      unfold Near <;> omega

/-- Common points of two closed neighborhoods force the centers to be within
two steps in one direction around the cycle. -/
private theorem overlapping {n x y a : Nat} (hx : x < n) (hy : y < n)
    (ha : Near n x a) (hb : Near n y a) :
    x = y ∨ y = right n x ∨ y = right n (right n x) ∨
      x = right n y ∨ x = right n (right n y) := by
  have hlx := left_cases hx
  have hrx := right_cases hx
  have hrxx := right_cases (right_bound hx)
  have hly := left_cases hy
  have hry := right_cases hy
  have hryy := right_cases (right_bound hy)
  unfold Near at ha hb
  omega

theorem separate {n : Nat} (hn : 18 ≤ n) (A : Nat → Prop)
    (cover : ∀ x, x < n → A (left n x) ∨ A x ∨ A (right n x))
    (outer : ∀ x, x < n → A (left n x) ∨ A (right n (right n x)))
    (x y : Nat) (hx : x < n) (hy : y < n) (hne : x ≠ y) :
    ∃ a, a < n ∧ A a ∧
      ((Near n x a ∧ ¬Near n y a) ∨ (Near n y a ∧ ¬Near n x a)) := by
  by_cases fwd : y = right n x ∨ y = right n (right n x)
  · exact forward hn hx hy fwd A (outer x hx)
  by_cases rev : x = right n y ∨ x = right n (right n y)
  · obtain ⟨a, ha, hs, hd⟩ := forward hn hy hx rev A (outer y hy)
    exact ⟨a, ha, hs, hd.symm⟩
  have disjoint (a : Nat) (ha : Near n x a) : ¬ Near n y a := by
    intro hb
    rcases overlapping hx hy ha hb with h | h | h | h | h
    · exact hne h
    · exact fwd (Or.inl h)
    · exact fwd (Or.inr h)
    · exact rev (Or.inl h)
    · exact rev (Or.inr h)
  have emit (a : Nat) (ha : a < n) (hs : A a) (hz : Near n x a) : Witness n A x y :=
    ⟨a, ha, hs, Or.inl ⟨hz, disjoint a hz⟩⟩
  rcases cover x hx with h | h | h
  · exact emit _ (left_bound hx) h (Or.inl rfl)
  · exact emit _ hx h (Or.inr (Or.inl rfl))
  · exact emit _ (right_bound hx) h (Or.inr (Or.inr rfl))

end R096.LargeRoute.SigGeometry
