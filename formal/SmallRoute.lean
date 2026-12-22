import Prefixes

namespace R096
namespace SmallWitness

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem sameCode {m : Nat} {s t : Code m}
    (eq : ∀ (i : Fin m) (odd : Bool), s (i, odd) = t (i, odd)) : s = t :=
  funext fun ⟨i, odd⟩ => eq i odd

-- Checking both endpoints pointwise also checks the last computed prefix.
local macro "certify_path" : tactic =>
  `(tactic| {
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply sameCode
      decide
    · apply sameCode
      decide
    · unfold allowed
      decide
    · unfold Move
      decide
  })

theorem path4 : Path 4 (candidate 4) (2 * 4) s4 := by certify_path

theorem path5 : Path 5 (candidate 5) (2 * 5) s5 := by certify_path

theorem path6 : Path 6 (candidate 6) (2 * 6) s6 := by certify_path

theorem path7 : Path 7 (candidate 7) (2 * 7) s7 := by certify_path

theorem path8 : Path 8 (candidate 8) (2 * 8) s8 := by certify_path

/-- Every obligation up to the endpoint comparison still passes on the shortened input. -/
theorem cut4_prefix :
    cut4 0 = E 4 ∧
    (∀ t : Fin (7+1), allowed (candidate 4) (cut4 t.val)) ∧
    (∀ t : Fin 7, Move (cut4 t.val) (cut4 (t.val+1))) := by
  refine ⟨?_, ?_, ?_⟩
  · apply sameCode
    decide
  · unfold allowed
    decide
  · unfold Move
    decide

/-- At the shortened endpoint the even sensor with original label 6 remains. -/
theorem cut4_endpoint :
    ((vertices 4).filter (cut4 7)).map label = [1, 3, 5, 6, 7] ∧ cut4 7 ≠ O 4 := by
  constructor
  · decide
  · intro eq
    have different : cut4 7 (3, false) ≠ O 4 (3, false) := by decide
    exact different (congrFun eq (3, false))

theorem cut4_rejected : ¬ Path 4 (candidate 4) 7 cut4 :=
  fun p => cut4_endpoint.2 p.finish

end SmallWitness

/-- Fixed-label routes on C₈, C₁₀, C₁₂, C₁₄ and C₁₆. -/
theorem small_route : ∀ m, 4 ≤ m → m ≤ 8 → Route m (candidate m) (2*m) := by
  intro m lo hi
  have cases_m : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases cases_m with h | h | h | h | h <;> subst m
  · exact ⟨_, SmallWitness.path4⟩
  · exact ⟨_, SmallWitness.path5⟩
  · exact ⟨_, SmallWitness.path6⟩
  · exact ⟨_, SmallWitness.path7⟩
  · exact ⟨_, SmallWitness.path8⟩

end R096
