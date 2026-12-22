import LargeSchedule

namespace R096.LargeRoute
namespace Counting

-- The contribution of the half-open interval [a,b) in the original cell order.
private def band (a b k : Nat) : Nat := if a ≤ k ∧ k < b then 1 else 0

private theorem sumBand (m a b : Nat) :
    total (fun i : Fin m => band a b i.val) = min m b - min m a := by
  induction m generalizing a b with
  | zero => simp [total]
  | succ m ih =>
    change band a b 0 + total (fun i : Fin m => band a b (i.val+1)) = _
    have shift (i : Fin m) : band a b (i.val+1) = band (a-1) (b-1) i.val := by
      unfold band
      split <;> split <;> omega
    simp only [shift, ih]
    unfold band
    split <;> omega

private theorem sumAdd {m : Nat} (f g : Fin m → Nat) :
    total (fun i => f i + g i) = total f + total g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [total, ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

-- Odd cells form an initial interval. Even removal visits 2,...,m-2,0,1,m-1.
private def oddEnd (m t : Nat) := if t ≤ 3 then t else min m (t/2+2)
private def front (m t : Nat) :=
  if t < 2*m-2 then 0 else if t < 2*m-1 then 1 else 2
private def bodyStart (m t : Nat) := min (m-1) (max 2 ((t+1)/2))
private def bodyEnd (m t : Nat) := if t < 2*m then m else m-1

private theorem bitDecide (p : Prop) [Decidable p] :
    bit (decide p) = (if p then 1 else 0) := by
  by_cases h : p <;> simp [h, bit]

private theorem oddCell {m : Nat} (t : Nat) (i : Fin m) :
    bit (s m t (i,true)) = band 0 (oddEnd m t) i.val := by
  have hi := i.isLt
  change bit (decide (oddTime i.val ≤ t)) = _
  rw [bitDecide (oddTime i.val ≤ t)]
  unfold oddTime oddEnd band
  repeat' first | omega | split

private theorem evenCell {m : Nat} (hm : 9 ≤ m) (t : Nat) (i : Fin m) :
    bit (s m t (i,false)) =
      band (front m t) 2 i.val + band (bodyStart m t) (bodyEnd m t) i.val := by
  have hi := i.isLt
  change bit (decide (t < evenTime m i.val)) = _
  rw [bitDecide (t < evenTime m i.val)]
  unfold evenTime front bodyStart bodyEnd band
  repeat' first | omega | split

private theorem sizeFormula (m t : Nat) (hm : 9 ≤ m) :
    size (s m t) = (2 - front m t) + (bodyEnd m t - bodyStart m t) + oddEnd m t := by
  unfold size
  simp only [evenCell hm, oddCell, sumAdd, sumBand]
  unfold front bodyEnd oddEnd bodyStart
  repeat' first | omega | split

private theorem early (m t : Nat) (hm : 9 ≤ m) (ht : t ≤ 3) :
    size (s m t) = m+t := by
  rw [sizeFormula m t hm]
  unfold front bodyEnd oddEnd bodyStart
  repeat' first | omega | split

private theorem middle (m i : Nat) (hm : 9 ≤ m) (lo : 2 ≤ i) (hi : i ≤ m-2) :
    size (s m (2*i)) = m+4 ∧ size (s m (2*i+1)) = m+3 := by
  rw [sizeFormula m _ hm, sizeFormula m _ hm]
  unfold front bodyEnd oddEnd bodyStart
  constructor <;> repeat' first | omega | split

private theorem late (m t : Nat) (hm : 9 ≤ m) (lo : 2*m-2 ≤ t) (hi : t ≤ 2*m) :
    size (s m t) = m + (2*m-t) := by
  rw [sizeFormula m t hm]
  unfold front bodyEnd oddEnd bodyStart
  repeat' first | omega | split

end Counting

theorem capacity (m : Nat) (hm : 9 ≤ m) (t : Fin (2*m+1)) : size (s m t.val) ≤ m+4 := by
  have ht := t.isLt
  by_cases first : t.val ≤ 3
  · rw [Counting.early m _ hm first]
    omega
  by_cases last : 2*m-2 ≤ t.val
  · rw [Counting.late m _ hm last (by omega)]
    omega
  obtain ⟨he, ho⟩ := Counting.middle m (t.val/2) hm (by omega) (by omega)
  rcases (show t.val = 2*(t.val/2) ∨ t.val = 2*(t.val/2)+1 by omega) with h | h
  · exact Nat.le_of_eq ((congrArg (fun n => size (s m n)) h).trans he)
  · calc
      size (s m t.val) = size (s m (2*(t.val/2)+1)) := congrArg (fun n => size (s m n)) h
      _ ≤ m+4 := by omega

theorem capacity_at_four (m : Nat) (hm : 9 ≤ m) : size (s m 4) = m+4 :=
  (Counting.middle m 2 hm (by decide) (by omega)).1

end R096.LargeRoute
