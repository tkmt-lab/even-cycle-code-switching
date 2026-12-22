import Basic

namespace R096.LowerBridge

private theorem count_pair {m : Nat} (e o : Fin m → Bool) :
    ((List.finRange m).filter e).length + ((List.finRange m).filter o).length =
      total (fun i => bit (e i) + bit (o i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have tail := ih (fun i => e i.succ) (fun i => o i.succ)
    simp only [bit] at tail
    rw [List.finRange_succ]
    cases he : e 0 <;> cases ho : o 0 <;>
      simp [List.filter, he, ho, List.filter_map, Function.comp_def, bit, total] <;> omega

/-- Count the installed labels of either parity in the original configuration. -/
theorem count_eq_size {m : Nat} (s : Code m) : FirstRemoval.installedCount (present s) = size s := by
  classical
  have decide_bit (b : Bool) (inst : Decidable (b = true)) : @decide (b = true) inst = b := by
    cases b <;> simp
  change ((List.finRange m).filter (fun i => @decide (s (i, false) = true) (Classical.propDecidable _))).length +
    ((List.finRange m).filter (fun i => @decide (s (i, true) = true) (Classical.propDecidable _))).length = _
  simp only [decide_bit]
  exact count_pair (fun i => s (i, false)) (fun i => s (i, true))

end R096.LowerBridge
