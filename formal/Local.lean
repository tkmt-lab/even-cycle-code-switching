import Gate

/-! Local consequences of the original ordered, labelled trace. -/
namespace R096.ThreeHole

def idx (m : Nat) (hm : 0 < m) (x : Int) : Fin m :=
  ⟨(x % (m : Int)).toNat, by
    have := Int.emod_nonneg x (show (m : Int) ≠ 0 by omega)
    have := Int.emod_lt_of_pos x (show (0 : Int) < m by omega)
    omega⟩

theorem idx_val (m : Nat) (hm : 0 < m) (x : Int) :
    ((idx m hm x).val : Int) = x % (m : Int) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

@[simp] theorem idx_fin {m : Nat} (hm : 0 < m) (i : Fin m) :
    idx m hm i.val = i := by
  apply Fin.ext
  have h := idx_val m hm i.val
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

private abbrev even {m : Nat} (hm : 0 < m) (x : Int) : Vertex m := (idx m hm x,false)
private abbrev odd {m : Nat} (hm : 0 < m) (x : Int) : Vertex m := (idx m hm x,true)

private theorem label_lt {m : Nat} (w : Vertex m) : label w < 2*m := by
  obtain ⟨i,b⟩ := w
  cases b <;> simp [label] <;> omega

private theorem label_inj {m : Nat} {w v : Vertex m} (h : label w = label v) : w = v := by
  obtain ⟨i,b⟩ := w
  obtain ⟨j,c⟩ := v
  cases b <;> cases c <;> simp [label] at h <;> simp [Fin.ext_iff] <;> omega

private theorem roll {n a : Nat} (ha : a < n) :
    (a+1) % n = (if a+1 = n then 0 else a+1) := by
  split
  next h => simp [h]
  next h => exact Nat.mod_eq_of_lt (by omega)

private theorem roll_inj {n a b : Nat} (ha : a < n) (hb : b < n)
    (h : (a+1) % n = (b+1) % n) : a = b := by
  rw [roll ha, roll hb] at h
  split at h <;> split at h <;> omega

private theorem even_next {m : Nat} (hm : 0 < m) (x : Int) :
    (label (even hm x) + 1) % (2*m) = label (odd hm x) := by
  have hb := (idx m hm x).isLt
  simp [label, Nat.mod_eq_of_lt (show 2*(idx m hm x).val + 1 < 2*m by omega)]

private theorem odd_next {m : Nat} (hm : 0 < m) (x : Int) :
    (label (odd hm x) + 1) % (2*m) = label (even hm (x+1)) := by
  have h₀ := idx_val m hm x
  have h₁ := idx_val m hm (x+1)
  have hs : (x+1) % (m:Int) = (x % (m:Int) + 1) % (m:Int) := by
    rw [Int.add_emod x 1, Int.add_emod (x % (m:Int)) 1, Int.emod_emod]
  rw [hs] at h₁
  have hb := (idx m hm x).isLt
  change (2*(idx m hm x).val + 1 + 1) % (2*m) = 2*(idx m hm (x+1)).val + 0
  rw [Nat.add_zero]
  by_cases h : (idx m hm x).val+1=m
  · rw [show x % (m : Int) + 1 = (m:Int) by omega, Int.emod_self] at h₁
    rw [show 2*(idx m hm x).val + 1 + 1 = 2*m by omega, Nat.mod_self]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h₁
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem closed_iff {m : Nat} (v p q w : Vertex m)
    (hp : (label p+1) % (2*m) = label v) (hq : (label v+1) % (2*m) = label q) :
    closed v w = true ↔ w = v ∨ w = p ∨ w = q := by
  simp only [closed, Bool.or_eq_true, beq_iff_eq, hq]
  constructor
  · rintro ((a | b) | c)
    · exact Or.inl (label_inj a.symm)
    · exact Or.inr (Or.inr (label_inj b.symm))
    · exact Or.inr (Or.inl (label_inj (roll_inj (label_lt w) (label_lt p) (c.trans hp.symm))))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr hp
    · exact Or.inl (Or.inr rfl)

private theorem closed_even {m : Nat} (hm : 0 < m) (x : Int) (w : Vertex m) :
    closed (even hm x) w = true ↔ w = even hm x ∨ w = odd hm (x-1) ∨ w = odd hm x := by
  apply closed_iff
  · simpa using odd_next hm (x-1)
  · exact even_next hm x

private theorem closed_odd {m : Nat} (hm : 0 < m) (x : Int) (w : Vertex m) :
    closed (odd hm x) w = true ↔ w = odd hm x ∨ w = even hm x ∨ w = even hm (x+1) :=
  closed_iff _ _ _ _ (even_next hm x) (odd_next hm x)

private theorem listed {m : Nat} (w : Vertex m) : w ∈ vertices m := by
  obtain ⟨i,b⟩ := w
  cases b <;> apply List.mem_flatMap.mpr <;> exact ⟨i, by simp, by simp⟩

private theorem identified {m : Nat} {s : Code m} (hs : identifies s = true) (v : Vertex m) :
    (∃ w, s w = true ∧ closed v w = true) ∧
    ∀ u, v ≠ u → trace s v ≠ trace s u := by
  have h := List.all_eq_true.mp hs v (listed v)
  obtain ⟨hn,hd⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · cases ht : trace s v with
    | nil => simp [ht] at hn
    | cons w l =>
      have hw : w ∈ trace s v := by simp [ht]
      exact ⟨w, Bool.and_eq_true_iff.mp (List.mem_filter.mp hw).2⟩
  · intro u hu
    have pair := List.all_eq_true.mp hd u (listed u)
    simpa [hu] using pair

private theorem force {m : Nat} {s : Code m} (v u z k : Vertex m)
    (hd : trace s v ≠ trace s u) (hz : s z = false)
    (same : ∀ w, w ≠ z → w ≠ k → (closed v w = true ↔ closed u w = true)) :
    s k = true := by
  cases hk : s k with
  | true => rfl
  | false =>
    exfalso
    apply hd
    unfold trace
    apply congrArg (fun p : Vertex m → Bool => (vertices m).filter p)
    funext w
    by_cases wz : w = z
    · simp [wz,hz]
    by_cases wk : w = k
    · simp [wk,hk]
    have eqv := same w wz wk
    cases hv : closed v w <;> cases hu : closed u w <;> simp_all

/-- Forced outer odd labels, a covering odd label for the hole, and the
intervening odd label if the next even label is absent. -/
theorem localRules {m : Nat} (hm : 9 ≤ m) (s : Code m) (hs : identifies s = true)
    (x : Int) (hole : s (idx m (by omega) x,false) = false) :
    s (idx m (by omega) (x-2),true) = true ∧
    s (idx m (by omega) (x+1),true) = true ∧
    (s (idx m (by omega) (x-1),true) = true ∨ s (idx m (by omega) x,true) = true) ∧
    (s (idx m (by omega) (x+1),false) = false → s (idx m (by omega) x,true) = true) := by
  have h : 0 < m := by omega
  refine ⟨?_,?_,?_,?_⟩
  · apply force (even h (x-1)) (odd h (x-1)) (even h x) (odd h (x-2))
      ((identified hs _).2 _ (by simp [even, odd])) hole
    intro w hz hk
    rw [closed_even, closed_odd, show x-1-1=x-2 by omega, show x-1+1=x by omega]
    grind
  · apply force (even h (x+1)) (odd h x) (even h x) (odd h (x+1))
      ((identified hs _).2 _ (by simp [even, odd])) hole
    intro w hz hk
    rw [closed_even, closed_odd, show x+1-1=x by omega]
    grind
  · obtain ⟨w, installed, hw⟩ := (identified hs (even h x)).1
    rcases (closed_even ..).1 hw with rfl | rfl | rfl
    · simp [even, hole] at installed
    · exact Or.inl installed
    · exact Or.inr installed
  · intro nextHole
    obtain ⟨w, installed, hw⟩ := (identified hs (odd h x)).1
    rcases (closed_odd ..).1 hw with rfl | rfl | rfl
    · exact installed
    · simp [even, hole] at installed
    · simp [even, nextHole] at installed

end R096.ThreeHole
