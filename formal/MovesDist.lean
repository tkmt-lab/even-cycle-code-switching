import Gate

namespace R096.LargeRoute.MovesDist

private theorem totalSingleton {m : Nat} (j : Fin m) :
    total (fun i : Fin m => if i = j then 1 else 0) = 1 := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [total, Fin.succ_ne_zero, total_const]
    · simpa [total, Ne.symm (Fin.succ_ne_zero k)] using ih k

/-- One changed labelled vertex contributes exactly one to the cell-by-cell sum. -/
theorem ofUniqueFlip {m : Nat} {a b : Code m}
    (h : ∃ w : Vertex m, ∀ v : Vertex m, (a v ≠ b v) ↔ v = w) : Move a b := by
  obtain ⟨⟨j, side⟩, changed⟩ := h
  have atVertex (v : Vertex m) :
      delta (a v) (b v) = if v = (j, side) then 1 else 0 := by
    by_cases eq : v = (j, side)
    · simp [delta, eq, (changed (j, side)).2 rfl]
    · have same : a v = b v := by
        apply Classical.byContradiction
        intro different
        exact eq ((changed v).1 different)
      simp [delta, same, eq]
  unfold Move dist
  rw [← totalSingleton j]
  apply congrArg (total (m := m))
  funext i
  rw [atVertex (i, false), atVertex (i, true)]
  cases side <;> simp

end R096.LargeRoute.MovesDist
