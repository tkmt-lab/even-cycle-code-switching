import Gate

namespace R096.ThreeHoleLift
set_option autoImplicit false

private theorem eq_of_delta_zero (a b : Bool) (h : delta a b = 0) : a = b := by
  cases a <;> cases b <;> simp_all [delta]

private def tailCode {m : Nat} (a : Code (m+1)) : Code m :=
  fun v => a (v.1.succ, v.2)

private theorem eq_of_zero_dist {m : Nat} (a b : Code m) (h : dist a b = 0) : a = b := by
  induction m with
  | zero =>
    funext v
    exact Fin.elim0 v.1
  | succ m ih =>
    change delta (a (0,false)) (b (0,false)) + delta (a (0,true)) (b (0,true)) +
      dist (tailCode a) (tailCode b) = 0 at h
    have ht := ih (tailCode a) (tailCode b) (by omega)
    have head (c : Bool) : a (0,c) = b (0,c) := by
      cases c <;> apply eq_of_delta_zero <;> omega
    funext ⟨j,c⟩
    cases j using Fin.cases with
    | zero => exact head c
    | succ j => exact congrFun ht (j,c)

/-- A one-vertex move increasing the hole count removes an even sensor.
All odd labels, and all other even labels, retain their membership. -/
theorem removed_even_of_increase {m : Nat} {a b : Code m} (h : Move a b)
    (inc : holes a < holes b) :
    ∃ d : Fin m, a (d,false) = true ∧ b (d,false) = false ∧
      (∀ j : Fin m, a (j,true) = b (j,true)) ∧
      (∀ j : Fin m, j ≠ d → a (j,false) = b (j,false)) := by
  induction m with
  | zero => exact False.elim (Nat.lt_irrefl 0 inc)
  | succ m ih =>
    change delta (a (0,false)) (b (0,false)) + delta (a (0,true)) (b (0,true)) +
      dist (tailCode a) (tailCode b) = 1 at h
    change bit (!a (0,false)) + holes (tailCode a) <
      bit (!b (0,false)) + holes (tailCode b) at inc
    by_cases head : a (0,false) = b (0,false)
    · rw [head] at inc
      have tailInc : holes (tailCode a) < holes (tailCode b) := by omega
      have bound := holes_bound (tailCode a) (tailCode b)
      have tailMove : Move (tailCode a) (tailCode b) := by unfold Move; omega
      have oddHead : a (0,true) = b (0,true) := by
        apply eq_of_delta_zero
        omega
      obtain ⟨d, ha, hb, odd, other⟩ := ih tailMove tailInc
      refine ⟨d.succ, ha, hb, ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact oddHead
        | succ j => exact odd j
      · intro j
        cases j using Fin.cases with
        | zero => exact fun _ => head
        | succ j => exact fun ne => other j (fun eq => ne (congrArg Fin.succ eq))
    · have changeHead : delta (a (0,false)) (b (0,false)) = 1 := by simp [delta, head]
      rw [changeHead] at h
      have ht := eq_of_zero_dist (tailCode a) (tailCode b) (by omega)
      rw [ht] at inc
      have oddHead : a (0,true) = b (0,true) := by
        apply eq_of_delta_zero
        omega
      have oriented : a (0,false) = true ∧ b (0,false) = false := by
        cases ha : a (0,false) <;> cases hb : b (0,false) <;> simp_all [bit] <;> omega
      refine ⟨0, oriented.1, oriented.2, ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact oddHead
        | succ j => exact congrFun ht (j,true)
      · intro j
        cases j using Fin.cases with
        | zero => exact fun ne => False.elim (ne rfl)
        | succ j => exact fun _ => congrFun ht (j,false)

private theorem total_add_bits {m : Nat} (f g : Fin m → Nat) :
    total (fun i => f i + g i) = total f + total g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [total]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

private theorem even_count_add_holes {m : Nat} (a : Code m) :
    total (fun i => bit (a (i,false))) + holes a = m := by
  unfold holes
  rw [← total_add_bits]
  have complement (b : Bool) : bit b + bit (!b) = 1 := by cases b <;> rfl
  simp only [complement, total_const, Nat.one_mul]

/-- At the first three-hole state, the preceding state already meets
the stated size bound. Times and vertices are in the original path. -/
theorem first_three_capacity
    (hstatic : ∀ (m : Nat) (a : Code m), 9 ≤ m → identifies a = true → holes a = 3 →
      6 ≤ total (fun j : Fin m => bit (a (j,true))))
    {m k n : Nat} {s : Nat → Code m} (hm : 9 ≤ m) (p : Path m k n s) :
    ∃ i, i < n ∧ holes (s i) = 2 ∧ holes (s (i+1)) = 3 ∧
      (∀ t, t ≤ i → holes (s t) < 3) ∧
      (∃ d : Fin m, s i (d,false) = true ∧ s (i+1) (d,false) = false) ∧
      (∀ j : Fin m, s i (j,true) = s (i+1) (j,true)) ∧
      total (fun j => bit (s i (j,false))) = m - 2 ∧
      6 ≤ total (fun j => bit (s i (j,true))) ∧ m + 4 ≤ size (s i) := by
  obtain ⟨i, hi, htwo, hthree, hearlier⟩ := first_three_holes (by omega) p
  have step : Move (s i) (s (i+1)) := p.moves ⟨i, hi⟩
  have rise : holes (s i) < holes (s (i+1)) := by omega
  obtain ⟨d, present, absent, odds, _⟩ := removed_even_of_increase step rise
  have legal : identifies (s (i+1)) = true := (p.states ⟨i+1, by omega⟩).1
  have after := hstatic m (s (i+1)) hm legal hthree
  have before : 6 ≤ total (fun j => bit (s i (j,true))) := by
    simpa only [odds] using after
  have evens : total (fun j => bit (s i (j,false))) = m - 2 := by
    have h := even_count_add_holes (s i)
    omega
  refine ⟨i, hi, htwo, hthree, hearlier, ⟨d, present, absent⟩, odds, evens, before, ?_⟩
  unfold size
  rw [total_add_bits]
  omega

/-- The static three-hole inequality implies a surplus of at least four
for every legal path, including paths with repeated toggles. -/
theorem path_surplus_four
    (hstatic : ∀ (m : Nat) (s : Code m), 9 ≤ m → identifies s = true → holes s = 3 →
      6 ≤ total (fun i : Fin m => bit (s (i,true))))
    {m k n : Nat} {s : Nat → Code m} (hm : 9 ≤ m) (p : Path m k n s) : 4 ≤ k := by
  obtain ⟨i, hi, _, _, _, _, _, _, _, lower⟩ := first_three_capacity hstatic hm p
  have cap : size (s i) ≤ m + k := (p.states ⟨i, by omega⟩).2
  omega

end R096.ThreeHoleLift

#check @R096.ThreeHoleLift.path_surplus_four
#print axioms R096.ThreeHoleLift.removed_even_of_increase
#print axioms R096.ThreeHoleLift.first_three_capacity
#print axioms R096.ThreeHoleLift.path_surplus_four
