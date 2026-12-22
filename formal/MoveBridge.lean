import Basic

namespace R096.LowerBridge

private theorem total_zero {m : Nat} (f : Fin m → Nat) (hz : total f = 0)
    (i : Fin m) : f i = 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    change f 0 + total (fun k : Fin m => f k.succ) = 0 at hz
    refine Fin.cases (by omega) (fun j => ?_) i
    exact ih (fun k => f k.succ) (by omega) j

private theorem total_one {m : Nat} (f : Fin m → Nat) (h : total f = 1) :
    ∃ i, f i = 1 ∧ ∀ j, j ≠ i → f j = 0 := by
  induction m with
  | zero => simp [total] at h
  | succ m ih =>
    change f 0 + total (fun k : Fin m => f k.succ) = 1 at h
    by_cases hz : f 0 = 0
    · obtain ⟨i, hi, rest⟩ := ih (fun k => f k.succ) (by omega)
      refine ⟨i.succ, hi, ?_⟩
      intro j
      exact Fin.cases (fun _ => hz)
        (fun k ne => rest k (fun eq => ne (congrArg Fin.succ eq))) j
    · refine ⟨0, by omega, ?_⟩
      intro j
      exact Fin.cases (fun ne => (ne rfl).elim)
        (fun k _ => total_zero (fun a : Fin m => f a.succ) (by omega) k) j

private theorem pair_equal : ∀ a b c d : Bool,
    delta a c + delta b d = 0 → a = c ∧ b = d := by decide

private theorem pair_changed : ∀ a b c d : Bool,
    delta a c + delta b d = 1 → (a ≠ c ∧ b = d) ∨ (b ≠ d ∧ a = c) := by decide

/-- Distance one changes a single fixed label. At every other label the two
    Boolean readings agree, including the other label of the changed cell. -/
private theorem one_changed_vertex {m : Nat} {s t : Code m} (hmv : Move s t) :
    ∃ v, s v ≠ t v ∧ ∀ w, w ≠ v → s w = t w := by
  let cell (i : Fin m) := delta (s (i,false)) (t (i,false)) +
    delta (s (i,true)) (t (i,true))
  obtain ⟨i, hi, rest⟩ := total_one cell hmv
  obtain ⟨b, changeBit, stableBit⟩ : ∃ b : Bool,
      s (i,b) ≠ t (i,b) ∧ s (i,!b) = t (i,!b) := by
    rcases pair_changed _ _ _ _ hi with ⟨e,o⟩ | ⟨o,e⟩
    · exact ⟨false, e, o⟩
    · exact ⟨true, o, e⟩
  refine ⟨(i,b), changeBit, ?_⟩
  rintro ⟨j,c⟩ hne
  by_cases hj : j = i
  · subst j
    have hc : c = !b := by cases c <;> cases b <;> simp_all
    simpa only [hc] using stableBit
  · have both := pair_equal _ _ _ _ (rest j hj)
    cases c
    · exact both.1
    · exact both.2

/-- Carry a Gate move across the label correspondence, retaining the supplied
    legality of each endpoint. Both directions of a toggle are admitted. -/
theorem step_of_move {m : Nat} {s t : Code m}
    (hs : FirstRemoval.Legal (present s)) (ht : FirstRemoval.Legal (present t))
    (hmv : Move s t) : ∃ v, FirstRemoval.Step (present s) (present t) v := by
  obtain ⟨v, changed, same⟩ := one_changed_vertex hmv
  refine ⟨splitVertex v, hs, ht, ?_, ?_⟩
  · simp only [present, vertex_split]
    have toggle : ∀ a b : Bool, a ≠ b → (a = true ↔ ¬ b = true) := by decide
    exact toggle _ _ changed
  · intro x hx
    have diff : vertex x ≠ v := fun eq => hx (by simpa using congrArg splitVertex eq)
    simp only [present, same (vertex x) diff]

end R096.LowerBridge
