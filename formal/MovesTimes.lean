import LargeSchedule

namespace R096.LargeRoute.MovesTimes

private def editTime {m : Nat} (v : Vertex m) : Nat :=
  if v.2 then oddTime v.1.val else evenTime m v.1.val

private theorem editTime_injective {m : Nat} (hm : 9 ≤ m) (v w : Vertex m)
    (h : editTime v = editTime w) : v = w := by
  obtain ⟨⟨i, hi⟩, b⟩ := v
  obtain ⟨⟨j, hj⟩, c⟩ := w
  cases b <;> cases c <;>
    simp [editTime, oddTime, evenTime] at h <;>
    simp [Prod.mk.injEq, Fin.ext_iff] <;>
    (repeat' split at h) <;> omega

/-- Invert the time of the edit, keeping the cell and parity of the original vertex. -/
private theorem editTime_hits {m n : Nat} (hm : 9 ≤ m) (lo : 1 ≤ n) (hi : n ≤ 2*m) :
    ∃ w : Vertex m, editTime w = n := by
  by_cases first : n ≤ 3
  · refine ⟨(⟨n-1, by omega⟩, true), ?_⟩
    change oddTime (n-1) = n
    unfold oddTime
    split <;> omega
  by_cases tail0 : n = 2*m-2
  · refine ⟨(⟨0, by omega⟩, false), ?_⟩
    simpa [editTime, evenTime] using tail0.symm
  by_cases tail1 : n = 2*m-1
  · refine ⟨(⟨1, by omega⟩, false), ?_⟩
    simpa [editTime, evenTime] using tail1.symm
  by_cases last : n = 2*m
  · refine ⟨(⟨m-1, by omega⟩, false), ?_⟩
    change evenTime m (m-1) = n
    unfold evenTime
    (repeat' split) <;> omega
  by_cases even : n % 2 = 0
  · refine ⟨(⟨n/2+1, by omega⟩, true), ?_⟩
    change oddTime (n/2+1) = n
    unfold oddTime
    split <;> omega
  · refine ⟨(⟨n/2, by omega⟩, false), ?_⟩
    change evenTime m (n/2) = n
    unfold evenTime
    (repeat' split) <;> omega

private theorem changes_iff {m : Nat} (t : Nat) (v : Vertex m) :
    (s m t v ≠ s m (t+1) v) ↔ editTime v = t+1 := by
  obtain ⟨i, b⟩ := v
  cases b
  · change (decide (t < evenTime m i.val) ≠ decide (t+1 < evenTime m i.val)) ↔ _
    change _ ↔ evenTime m i.val = t+1
    by_cases h : t < evenTime m i.val <;> by_cases h' : t+1 < evenTime m i.val <;>
      simp [h, h'] <;> omega
  · change (decide (oddTime i.val ≤ t) ≠ decide (oddTime i.val ≤ t+1)) ↔ _
    change _ ↔ oddTime i.val = t+1
    by_cases h : oddTime i.val ≤ t <;> by_cases h' : oddTime i.val ≤ t+1 <;>
      simp [h, h'] <;> omega

theorem uniqueFlip {m : Nat} (hm : 9 ≤ m) (t : Fin (2*m)) :
    ∃ w : Vertex m, ∀ v : Vertex m, (s m t.val v ≠ s m (t.val+1) v) ↔ v = w := by
  obtain ⟨w, hw⟩ := editTime_hits (n := t.val+1) hm (by omega) (by omega)
  refine ⟨w, fun v => ?_⟩
  rw [changes_iff, ← hw]
  exact ⟨editTime_injective hm v w, congrArg editTime⟩

end R096.LargeRoute.MovesTimes
