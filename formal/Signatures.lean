import LargeSchedule
import CyclicLabels
import R096RouteGeometry
import ScheduleFacts

namespace R096.LargeRoute
open SigGeometry ScheduleFacts

private theorem labelBound {m} (v : Vertex m) : label v < 2*m := by
  obtain ⟨i,b⟩ := v
  cases b <;> simp [label] <;> omega

private theorem labelInjective {m} {v w : Vertex m} (h : label v = label w) : v = w := by
  obtain ⟨i,b⟩ := v
  obtain ⟨j,c⟩ := w
  cases b <;> cases c <;> simp [label] at h <;> simp [Fin.ext_iff] <;> omega

private theorem labelExists {m a : Nat} (ha : a < 2*m) : ∃ u : Vertex m, label u = a := by
  let i : Fin m := ⟨a/2, by omega⟩
  by_cases h : a % 2 = 1
  · exact ⟨(i,true), by simp [label,i]; omega⟩
  · exact ⟨(i,false), by simp [label,i]; omega⟩

private theorem activeLabel {m t} (u : Vertex m) :
    active m t (label u) ↔ s m t u = true := by
  obtain ⟨i,b⟩ := u
  cases b <;> simp [active, label, s, Nat.mul_comm 2,
    show (i.val * 2 + 1) / 2 = i.val by omega]

private theorem modRight {n a : Nat} (h : a < n) : (a+1) % n = right n a := by
  unfold right
  split
  next he => simp [he]
  next => exact Nat.mod_eq_of_lt (by omega)

private theorem closedNear {m} (x u : Vertex m) :
    closed x u = true ↔ Near (2*m) (label x) (label u) := by
  have hx := labelBound x
  have hu := labelBound u
  simp only [closed, Bool.or_eq_true, beq_iff_eq, modRight hx, modRight hu, Near]
  unfold left right
  split <;> split <;> split <;> omega

private theorem memberTrace {m} (q : Code m) (x u : Vertex m) :
    u ∈ trace q x ↔ q u = true ∧ Near (2*m) (label x) (label u) := by
  have h : u ∈ vertices m := by
    obtain ⟨i,b⟩ := u
    exact List.mem_flatMap.mpr ⟨i, by simp, by cases b <;> simp⟩
  simp [trace, h, closedNear]

private theorem coverWitness {m t : Nat} (hm : 9 ≤ m) (x : Vertex m) :
    ∃ u, u ∈ trace (s m t) x := by
  have hx := labelBound x
  have witness : ∃ a, a < 2*m ∧ active m t a ∧ Near (2*m) (label x) a := by
    rcases cover (t := t) hm (label x) hx with h | h | h
    · exact ⟨_, by unfold left; split <;> omega, h, Or.inl rfl⟩
    · exact ⟨_, hx, h, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, by unfold right; split <;> omega, h, Or.inr (Or.inr rfl)⟩
  obtain ⟨a,ha,installed,near⟩ := witness
  obtain ⟨u,rfl⟩ := labelExists ha
  exact ⟨u, (memberTrace _ _ _).2 ⟨(activeLabel u).1 installed,near⟩⟩

private theorem traceDistinct {m t : Nat} (hm : 9 ≤ m) (x y : Vertex m) (ne : x ≠ y) :
    trace (s m t) x ≠ trace (s m t) y := by
  obtain ⟨a,ha,installed,diff⟩ := separate (n := 2*m) (by omega) (active m t)
    (cover hm) (outer hm) (label x) (label y) (labelBound x) (labelBound y)
    (fun e => ne (labelInjective e))
  obtain ⟨u,rfl⟩ := labelExists ha
  have hu := (activeLabel u).1 installed
  intro same
  have iffMem : u ∈ trace (s m t) x ↔ u ∈ trace (s m t) y := by rw [same]
  simp only [memberTrace, hu, true_and] at iffMem
  rcases diff with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact hy (iffMem.mp hx)
  · exact hx (iffMem.mpr hy)

/-- Every labelled closed-neighborhood trace on the prescribed route is
nonempty and distinguishes its center at every time, including both endpoints. -/
theorem identifiesAt (m : Nat) (hm : 9 ≤ m) (t : Fin (2*m+1)) :
    identifies (s m t.val) = true := by
  apply List.all_eq_true.mpr
  intro x _
  apply Bool.and_eq_true_iff.mpr
  constructor
  · obtain ⟨u,hu⟩ := coverWitness (t := t.val) hm x
    cases h : trace (s m t.val) x with
    | nil => simp [h] at hu
    | cons v vs => rfl
  · apply List.all_eq_true.mpr
    intro y _
    by_cases eq : x = y
    · simp [eq]
    · simp [traceDistinct (t := t.val) hm x y eq]

end R096.LargeRoute
