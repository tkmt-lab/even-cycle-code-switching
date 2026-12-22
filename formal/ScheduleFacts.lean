import LargeSchedule
import CyclicLabels

namespace R096.LargeRoute.ScheduleFacts
open SigGeometry

/-- Membership at an original label, used only for labels below the circumference. -/
def active (m t a : Nat) : Prop :=
  if a % 2 = 1 then oddTime (a / 2) ≤ t else t < evenTime m (a / 2)

/-- An ordinary even hole at cell e can be paired with any odd cell up to e+1.
At the three exceptional even cells all odd vertices have already arrived. -/
private theorem timeOrder {m e o : Nat} (hm : 9 ≤ m) (ho : o < m)
    (h : e = 0 ∨ e = 1 ∨ e = m - 1 ∨ o ≤ e + 1) : oddTime o ≤ evenTime m e := by
  unfold oddTime evenTime
  repeat' split
  all_goals omega

/-- Either endpoint of a forward step of length 1 or 3 is present.
The second equality in the hypothesis is the step through label zero. -/
private theorem activeJump {m t a b d : Nat} (hm : 9 ≤ m)
    (ha : a < 2*m) (hb : b < 2*m) (hd : d = 1 ∨ d = 3)
    (hab : a + d = b ∨ a + d = b + 2*m) : active m t a ∨ active m t b := by
  by_cases ha' : a % 2 = 1
  · have hb' : b % 2 ≠ 1 := by omega
    simp [active, ha', hb']
    have h := timeOrder (e := b / 2) (o := a / 2) hm (by omega) (by omega)
    omega
  · have hb' : b % 2 = 1 := by omega
    simp [active, ha', hb']
    have h := timeOrder (e := a / 2) (o := b / 2) hm (by omega) (by omega)
    omega

private theorem nextSpec {n x : Nat} (hx : x < n) :
    right n x < n ∧ (x + 1 = right n x ∨ x + 1 = right n x + n) := by
  unfold right
  split <;> omega

private theorem prevSpec {n x : Nat} (hx : x < n) :
    left n x < n ∧ (left n x + 1 = x ∨ left n x + 1 = x + n) := by
  unfold left
  split <;> omega

theorem cover {m t : Nat} (hm : 9 ≤ m) (x : Nat) (hx : x < 2*m) :
    active m t (left (2*m) x) ∨ active m t x ∨ active m t (right (2*m) x) := by
  obtain ⟨hr, hstep⟩ := nextSpec hx
  exact Or.inr (activeJump hm hx hr (Or.inl rfl) hstep)

theorem outer {m t : Nat} (hm : 9 ≤ m) (x : Nat) (hx : x < 2*m) :
    active m t (left (2*m) x) ∨ active m t (right (2*m) (right (2*m) x)) := by
  obtain ⟨hl, hlstep⟩ := prevSpec hx
  obtain ⟨hr, hrstep⟩ := nextSpec hx
  obtain ⟨hrr, hrrstep⟩ := nextSpec hr
  exact activeJump hm hl hrr (Or.inr rfl) (by omega)

end R096.LargeRoute.ScheduleFacts
