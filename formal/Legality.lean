import Basic

namespace R096.LowerBridge

private theorem label_vertex {m} (v : FirstRemoval.V m) :
    label (vertex v) = (FirstRemoval.label v).val := by
  cases v <;> rfl

private theorem next_mod {d} (a : Fin d) :
    (FirstRemoval.next a).val = (a.val + 1) % d := by
  by_cases h : a.val + 1 < d
  · simp [FirstRemoval.next, h, Nat.mod_eq_of_lt h]
  · have e : a.val + 1 = d := by have := a.isLt; omega
    simp [FirstRemoval.next, e]

private theorem eq_prev_iff {d} (a b : Fin d) :
    a = FirstRemoval.prev b ↔ FirstRemoval.next a = b :=
  ⟨fun h => by rw [h, FirstRemoval.next_prev],
   fun h => by rw [← h, FirstRemoval.prev_next]⟩

/-- Both numeric successor tests include the edge from the last label to zero. -/
theorem closed_iff {m} (v x : FirstRemoval.V m) :
    FirstRemoval.closed v x ↔ closed (vertex v) (vertex x) = true := by
  rw [FirstRemoval.closed_numeric, eq_prev_iff]
  simp only [closed, label_vertex, Bool.or_eq_true, beq_iff_eq, Fin.ext_iff, next_mod]
  grind

private theorem mem_vertices {m} (u : Vertex m) : u ∈ vertices m := by
  rcases u with ⟨i, b⟩
  apply List.mem_flatMap.mpr
  exact ⟨i, by simp, by cases b <;> simp⟩

private theorem sig_iff_test {m} (s : Code m) (v x : FirstRemoval.V m) :
    FirstRemoval.sig (present s) v x ↔ (s (vertex x) && closed (vertex v) (vertex x)) = true := by
  simp [FirstRemoval.sig, present, closed_iff, and_comm]

private theorem sig_iff_trace {m} (s : Code m) (v x : FirstRemoval.V m) :
    FirstRemoval.sig (present s) v x ↔ vertex x ∈ trace s (vertex v) := by
  simp [sig_iff_test, trace, mem_vertices]

/-- Equal signatures select the same labels in the same enumeration order. -/
private theorem trace_eq_of_sig_eq {m} {s : Code m} {v w : FirstRemoval.V m}
    (same : FirstRemoval.sig (present s) v = FirstRemoval.sig (present s) w) :
    trace s (vertex v) = trace s (vertex w) := by
  unfold trace
  apply congrArg (fun p : Vertex m → Bool => (vertices m).filter p)
  funext u
  have hu := (sig_iff_test s v (splitVertex u)).symm.trans
    ((iff_of_eq (congrFun same (splitVertex u))).trans (sig_iff_test s w (splitVertex u)))
  simp only [vertex_split] at hu
  exact Bool.eq_iff_iff.mpr hu

theorem legal_of_identifies {m} {s : Code m} (h : identifies s = true) :
    FirstRemoval.Legal (present s) := by
  unfold identifies at h
  have row (v : Vertex m) := List.all_eq_true.mp h v (mem_vertices v)
  constructor
  · intro v
    have cover := (Bool.and_eq_true_iff.mp (row (vertex v))).1
    cases ht : trace s (vertex v) with
    | nil => simp [ht] at cover
    | cons u us =>
      refine ⟨splitVertex u, (sig_iff_trace s v _).mpr ?_⟩
      simp [ht]
  · intro v w hvw same
    have sep := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (row (vertex v))).2
      (vertex w) (mem_vertices _)
    have ne : vertex v ≠ vertex w := fun eqn => hvw (by simpa using congrArg splitVertex eqn)
    simp [ne, trace_eq_of_sig_eq same] at sep

end R096.LowerBridge
