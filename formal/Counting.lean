import Gate

namespace R096.ThreeHole

/-- The labels passing a Boolean test, in their original order. -/
private def selected {m : Nat} (p : Fin m → Bool) : List (Fin m) :=
  (List.finRange m).filter p

private theorem length_selected {m : Nat} (p : Fin m → Bool) :
    (selected p).length = total (fun i => bit (p i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have tail := ih (fun i => p i.succ)
    simp only [selected] at tail ⊢
    rw [List.finRange_succ]
    cases h : p 0 <;>
      simp [h, List.filter_map, Function.comp_def, total, bit, tail, Nat.add_comm]

private theorem mem_selected {m : Nat} (p : Fin m → Bool) (i : Fin m) :
    i ∈ selected p ↔ p i = true := by
  simp [selected]

private theorem sorted_selected {m : Nat} (p : Fin m → Bool) :
    (selected p).Pairwise (fun x y => x.val < y.val) := by
  have h : (List.finRange m).Pairwise (fun x y => x.val < y.val) := by
    rw [List.pairwise_iff_getElem]
    intros
    simp_all
  exact h.filter _

/-- Read the three missing even cells in increasing order of their original labels. -/
theorem threeIndices {m : Nat} (s : Code m) (h : holes s = 3) :
    ∃ i j k : Fin m, i.val < j.val ∧ j.val < k.val ∧
      s (i,false) = false ∧ s (j,false) = false ∧ s (k,false) = false := by
  let p : Fin m → Bool := fun i => !s (i, false)
  have len : (selected p).length = 3 := (length_selected p).trans h
  have ord := sorted_selected p
  generalize he : selected p = l at len ord
  rcases l with _ | ⟨i,l⟩ <;> simp at len
  rcases l with _ | ⟨j,l⟩ <;> simp at len
  rcases l with _ | ⟨k,l⟩ <;> simp at len
  have hole (x : Fin m) (hx : x ∈ i :: j :: k :: l) : s (x,false) = false := by
    rw [← he] at hx
    simpa [p] using (mem_selected p x).mp hx
  simp only [List.pairwise_cons] at ord
  exact ⟨i,j,k,ord.1 j (by simp),ord.2.1 k (by simp),
    hole i (by simp),hole j (by simp),hole k (by simp)⟩

/-- A list of distinct installed odd labels contributes once per witness to Gate.total. -/
theorem countWitnesses {m : Nat} (s : Code m) (l : List (Fin m)) (hn : l.Nodup)
    (hs : ∀ i ∈ l, s (i,true) = true) : l.length ≤ total (fun i => bit (s (i,true))) := by
  rw [← length_selected (fun i => s (i,true))]
  apply hn.length_le_of_subset
  intro i hi
  exact (mem_selected _ _).2 (hs i hi)

end R096.ThreeHole
