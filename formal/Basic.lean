import Gate
import FirstRemoval

namespace R096.LowerBridge

/-- The two representations keep the same cell index and parity. -/
def vertex {m : Nat} : FirstRemoval.V m → Vertex m
  | .E j => (j, false)
  | .O j => (j, true)

def splitVertex {m : Nat} : Vertex m → FirstRemoval.V m
  | (j, false) => .E j
  | (j, true) => .O j

@[simp] theorem split_vertex {m : Nat} (v : FirstRemoval.V m) :
    splitVertex (vertex v) = v := by cases v <;> rfl

@[simp] theorem vertex_split {m : Nat} (v : Vertex m) :
    vertex (splitVertex v) = v := by
  obtain ⟨j, b⟩ := v
  cases b <;> rfl

def present {m : Nat} (s : Code m) (v : FirstRemoval.V m) : Prop :=
  s (vertex v) = true

theorem present_start (m : Nat) : present (E m) = FirstRemoval.evens := by
  funext v
  cases v <;> simp [present, vertex, E, FirstRemoval.evens]

end R096.LowerBridge
