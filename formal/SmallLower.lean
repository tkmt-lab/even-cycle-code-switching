import Legality
import MoveBridge
import CountBridge

namespace R096.LowerBridge

/-- Keep the entire good prefix, including returns to a previously visited state. -/
private theorem firstFailure (good : Nat → Prop) (start : good 0) (n : Nat) :
    (∀ t, t ≤ n → good t) ∨
      ∃ i, i < n ∧ (∀ t, t ≤ i → good t) ∧ ¬ good (i+1) := by
  induction n with
  | zero =>
    apply Or.inl
    intro t ht
    obtain rfl : t = 0 := by omega
    exact start
  | succ n ih =>
    rcases ih with before | ⟨i, hi, before, loss⟩
    · by_cases last : good (n+1)
      · apply Or.inl
        intro t ht
        rcases Nat.lt_or_eq_of_le ht with h | rfl
        · exact before t (by omega)
        · exact last
      · exact Or.inr ⟨n, Nat.lt_succ_self n, before, last⟩
    · exact Or.inr ⟨i, by omega, before, loss⟩

private theorem path_step {m k n : Nat} {s : Nat → Code m} (p : Path m k n s)
    (t : Nat) (ht : t < n) :
    ∃ v, FirstRemoval.Step (present (s t)) (present (s (t+1))) v :=
  step_of_move (legal_of_identifies (p.states ⟨t, by omega⟩).1)
    (legal_of_identifies (p.states ⟨t+1, by omega⟩).1) (p.moves ⟨t, ht⟩)

private theorem path_prefix {m k n : Nat} {s : Nat → Code m} (p : Path m k n s)
    (i : Nat) (hi : i ≤ n) (before : ∀ t, t ≤ i → ∀ j, present (s t) (.E j)) :
    FirstRemoval.Prefix (present (s i)) := by
  induction i with
  | zero =>
    rw [p.start, present_start]
    exact FirstRemoval.Prefix.start
  | succ i ih =>
    obtain ⟨v, step⟩ := path_step p i (by omega)
    apply FirstRemoval.Prefix.snoc (ih (by omega) (fun t ht => before t (by omega))) step
    rintro j rfl ⟨_, absent⟩
    exact absent (before (i+1) (by omega) j)

/-- The capacity bound is taken at the last state of the actual prefix. -/
theorem route_peak {m k n : Nat} (hm : 4 ≤ m) (route : Route m k n) : 3 ≤ k := by
  classical
  obtain ⟨s, p⟩ := route
  let good (t : Nat) := ∀ j, present (s t) (.E j)
  have start : good 0 := by
    intro j
    rw [p.start]
    rfl
  have finish : ¬ good n := by
    intro all
    have atZero := all (⟨0, by omega⟩ : Fin m)
    rw [p.finish] at atZero
    contradiction
  rcases firstFailure good start n with all | ⟨i, hi, before, loss⟩
  · exact False.elim (finish (all n (Nat.le_refl n)))
  · change ¬ ∀ j, present (s (i+1)) (.E j) at loss
    obtain ⟨h, absent⟩ := Classical.not_forall.mp loss
    obtain ⟨v, move⟩ := path_step p i hi
    have center : v = .E h := by
      apply Classical.byContradiction
      intro ne
      exact absent ((move.2.2.2 (.E h) (Ne.symm ne)).mpr (before i (Nat.le_refl i) h))
    subst v
    have hist := path_prefix p i (Nat.le_of_lt hi) before
    obtain ⟨_, _, _, _, _, _, bound⟩ := FirstRemoval.first_removal (by omega) h hist move
    have peak := bound hm
    rw [count_eq_size] at peak
    have cap : size (s i) ≤ m+k := (p.states ⟨i, by omega⟩).2
    omega

end R096.LowerBridge

/-- Every route on C₈ through C₁₆ needs at least three spare sensors. -/
theorem small_lower : R096.SmallLower := by
  intro m hm small k n below route
  have hne : m ≠ 3 := by omega
  simp [R096.candidate, hne, small] at below
  have peak := R096.LowerBridge.route_peak hm route
  omega
