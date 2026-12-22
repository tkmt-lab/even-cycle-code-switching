import Std

namespace FirstRemoval

inductive V (m : Nat) where
  | E (i : Fin m)
  | O (i : Fin m)
  deriving DecidableEq, Repr

/-- Fixed numeric labels, in cyclic order E₀,O₀,E₁,O₁,… . -/
def label {m} : V m → Fin (2*m)
  | .E i => ⟨2*i.val, by have := i.isLt; omega⟩
  | .O i => ⟨2*i.val+1, by have := i.isLt; omega⟩

theorem labels_bijective {m : Nat} :
    (∀ x y : V m, label x = label y → x = y) ∧
    (∀ k : Fin (2*m), ∃ x : V m, label x = k) := by
  constructor
  · intro x y eqn
    have e := congrArg Fin.val eqn
    cases x <;> cases y <;> simp [label] at e ⊢ <;> omega
  · intro k
    let i : Fin m := ⟨k.val / 2, by have := k.isLt; omega⟩
    by_cases even : k.val % 2 = 0
    · exact ⟨.E i, Fin.ext (by dsimp [label, i]; omega)⟩
    · exact ⟨.O i, Fin.ext (by dsimp [label, i]; omega)⟩

def prev {m} (i : Fin m) : Fin m :=
  ⟨if i.val = 0 then m-1 else i.val-1, by have := i.isLt; split <;> omega⟩

def next {m} (i : Fin m) : Fin m :=
  ⟨if i.val+1 < m then i.val+1 else 0, by have := i.isLt; split <;> omega⟩

@[simp] theorem next_prev {m} (i : Fin m) : next (prev i) = i := by
  apply Fin.ext
  have := i.isLt
  simp only [next, prev]
  split <;> split <;> omega

@[simp] theorem prev_next {m} (i : Fin m) : prev (next i) = i := by
  apply Fin.ext
  have := i.isLt
  simp only [next, prev]
  split <;> split <;> omega

abbrev Code (m : Nat) := V m → Prop

def closed {m} : V m → V m → Prop
  | .E i, x => x = .E i ∨ x = .O (prev i) ∨ x = .O i
  | .O i, x => x = .O i ∨ x = .E i ∨ x = .E (next i)

def sig {m} (C : Code m) (v x : V m) : Prop := closed v x ∧ C x

def Legal {m} (C : Code m) : Prop :=
  (∀ v, ∃ x, sig C v x) ∧ (∀ v w, v ≠ w → sig C v ≠ sig C w)

def Step {m} (P Q : Code m) (v : V m) : Prop :=
  Legal P ∧ Legal Q ∧ (P v ↔ ¬ Q v) ∧ (∀ x, x ≠ v → (Q x ↔ P x))

def evens {m} : Code m
  | .E _ => True
  | .O _ => False

/-- A finite legal history with no even deletion. The step may toggle any vertex. -/
inductive Prefix {m : Nat} : Code m → Prop where
  | start : Prefix evens
  | snoc {P Q : Code m} {v : V m} (before : Prefix P) (move : Step P Q v)
      (noRemoval : ∀ i, v = .E i → ¬ (P v ∧ ¬ Q v)) : Prefix Q

def assembled {m} (S : Fin m → Prop) : Code m
  | .E _ => True
  | .O i => S i

theorem prefix_evens {m} {P : Code m} (hist : Prefix P) : ∀ i, P (.E i) := by
  induction hist with
  | start => intro i; trivial
  | @snoc P Q v _ move noRemoval ih =>
    intro i
    by_cases eqn : v = .E i
    · subst v
      exact False.elim (noRemoval i rfl ⟨ih i, move.2.2.1.mp (ih i)⟩)
    · exact (move.2.2.2 _ (Ne.symm eqn)).mpr (ih i)

theorem prefix_form {m} {P : Code m} (hist : Prefix P) :
    P = assembled (fun i => P (.O i)) := by
  funext x
  cases x with
  | E i => exact propext ⟨fun _ => trivial, fun _ => prefix_evens hist i⟩
  | O _ => rfl

/-- The deleted center must see at least one of its two neighboring odd labels. -/
theorem center_choice {m} {Q : Code m} (h : Fin m) (ok : Legal Q)
    (hole : ¬ Q (.E h)) : Q (.O (prev h)) ∨ Q (.O h) := by
  obtain ⟨x, hx, present⟩ := ok.1 (.E h)
  rcases hx with rfl | rfl | rfl
  · exact False.elim (hole present)
  · exact Or.inl present
  · exact Or.inr present

theorem forced_left {m} {Q : Code m} (h : Fin m) (ok : Legal Q)
    (hole : ¬ Q (.E h)) : Q (.O (prev (prev h))) := by
  apply Classical.byContradiction
  intro absent
  apply ok.2 (.E (prev h)) (.O (prev h)) (by intro e; cases e)
  funext x
  apply propext
  simp only [sig, closed, next_prev]
  constructor
  · rintro ⟨a | b | c, hx⟩
    · exact ⟨Or.inr (Or.inl a), hx⟩
    · exact False.elim (absent (b ▸ hx))
    · exact ⟨Or.inl c, hx⟩
  · rintro ⟨a | b | c, hx⟩
    · exact ⟨Or.inr (Or.inr a), hx⟩
    · exact ⟨Or.inl b, hx⟩
    · exact False.elim (hole (c ▸ hx))

theorem forced_right {m} {Q : Code m} (h : Fin m) (ok : Legal Q)
    (hole : ¬ Q (.E h)) : Q (.O (next h)) := by
  apply Classical.byContradiction
  intro absent
  apply ok.2 (.E (next h)) (.O h) (by intro e; cases e)
  funext x
  apply propext
  simp only [sig, closed, prev_next]
  constructor
  · rintro ⟨a | b | c, hx⟩
    · exact ⟨Or.inr (Or.inr a), hx⟩
    · exact ⟨Or.inl b, hx⟩
    · exact False.elim (absent (c ▸ hx))
  · rintro ⟨a | b | c, hx⟩
    · exact ⟨Or.inr (Or.inl a), hx⟩
    · exact False.elim (hole (b ▸ hx))
    · exact ⟨Or.inl c, hx⟩

theorem first_removal_odds {m} {P Q : Code m} (h : Fin m) (hist : Prefix P)
    (move : Step P Q (.E h)) :
    (P (.O (prev h)) ∨ P (.O h)) ∧ P (.O (prev (prev h))) ∧ P (.O (next h)) := by
  have hole := move.2.2.1.mp (prefix_evens hist h)
  have unchanged (j : Fin m) : Q (.O j) → P (.O j) :=
    (move.2.2.2 _ (by intro e; cases e)).mp
  exact ⟨(center_choice h move.2.1 hole).elim
    (fun l => Or.inl (unchanged _ l)) (fun r => Or.inr (unchanged _ r)),
    unchanged _ (forced_left h move.2.1 hole), unchanged _ (forced_right h move.2.1 hole)⟩


/-- Agreement of the split representation with the ordinary numbered cycle,
    including its wraparound edge. -/
theorem closed_numeric {m} (v x : V m) :
    closed v x ↔ label x = label v ∨ label x = prev (label v) ∨
      label x = next (label v) := by
  have inj (a b : V m) : label a = label b ↔ a = b :=
    ⟨labels_bijective.1 a b, congrArg label⟩
  have oddRight (i : Fin m) : next (label (.E i)) = label (.O i) := by
    apply Fin.ext
    have := i.isLt
    simp only [label, next]
    simp [show 2*i.val+1 < 2*m by omega]
  have evenRight (i : Fin m) : next (label (.O i)) = label (.E (next i)) := by
    apply Fin.ext
    have := i.isLt
    simp only [label, next]
    by_cases b : i.val+1 < m
    · simp [b, show 2*i.val+1+1 < 2*m by omega]; omega
    · simp [b, show ¬ 2*i.val+1+1 < 2*m by omega]
  cases v with
  | E i =>
    have left := congrArg prev (evenRight (prev i))
    simp only [prev_next, next_prev] at left
    rw [← left, oddRight, inj, inj, inj]
    rfl
  | O i =>
    have left := congrArg prev (oddRight i)
    simp only [prev_next] at left
    rw [← left, evenRight, inj, inj, inj]
    rfl

private theorem prev_value_cases {m : Nat} (i : Fin m) :
    (i.val = 0 ∧ (prev i).val = m - 1) ∨
    (0 < i.val ∧ (prev i).val = i.val - 1) := by
  by_cases hz : i.val = 0
  · exact Or.inl ⟨hz, by simp [prev, hz]⟩
  · exact Or.inr ⟨by omega, by simp [prev, hz]⟩

private theorem next_value_cases {m : Nat} (i : Fin m) :
    (i.val + 1 < m ∧ (next i).val = i.val + 1) ∨
    (i.val + 1 = m ∧ (next i).val = 0) := by
  have hi := i.isLt
  by_cases hs : i.val + 1 < m
  · exact Or.inl ⟨hs, by simp [next, hs]⟩
  · exact Or.inr ⟨by omega, by simp [next, hs]⟩

theorem index_facts {m : Nat} (hm : 3 ≤ m) (h : Fin m) :
    prev (prev h) ≠ prev h ∧ prev (prev h) ≠ h ∧
    next h ≠ prev h ∧ next h ≠ h ∧
    (m = 3 → prev (prev h) = next h) ∧
    (4 ≤ m → prev (prev h) ≠ next h) := by
  have hh := h.isLt
  have vals :
      (prev (prev h)).val ≠ (prev h).val ∧ (prev (prev h)).val ≠ h.val ∧
      (next h).val ≠ (prev h).val ∧ (next h).val ≠ h.val ∧
      (m = 3 → (prev (prev h)).val = (next h).val) ∧
      (4 ≤ m → (prev (prev h)).val ≠ (next h).val) := by
    rcases prev_value_cases h with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases prev_value_cases (prev h) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases next_value_cases h with ⟨_, _⟩ | ⟨_, _⟩ <;>
      (repeat' apply And.intro) <;> (repeat' intro) <;> omega
  obtain ⟨a, b, c, d, e, f⟩ := vals
  exact ⟨fun eq => a (congrArg Fin.val eq), fun eq => b (congrArg Fin.val eq),
    fun eq => c (congrArg Fin.val eq), fun eq => d (congrArg Fin.val eq),
    fun hm3 => Fin.ext (e hm3), fun hm4 eq => f hm4 (congrArg Fin.val eq)⟩

/-- Each fixed vertex occurs once: even and odd lists are indexed independently. -/
noncomputable def installedLabels {m : Nat} (P : Fin m → Prop) : List (Fin m) := by
  classical
  exact (List.finRange m).filter (fun i => decide (P i))

noncomputable def installedCount {m : Nat} (C : Code m) : Nat :=
  (installedLabels (fun i => C (.E i))).length +
  (installedLabels (fun i => C (.O i))).length

theorem installedLabels_nodup {m : Nat} (P : Fin m → Prop) :
    (installedLabels P).Nodup := by
  classical
  exact List.Pairwise.filter _ (List.nodup_finRange m)

private theorem mem_installedLabels {m : Nat} {P : Fin m → Prop} {i : Fin m}
    (hi : P i) : i ∈ installedLabels P := by
  classical
  simp [installedLabels, hi]

private theorem even_count {m : Nat} {C : Code m} (he : ∀ i, C (.E i)) :
    (installedLabels (fun i => C (.E i))).length = m := by
  classical
  have hall : (List.finRange m).filter (fun i => decide (C (.E i))) = List.finRange m :=
    List.filter_eq_self.mpr (by simp [he])
  simp only [installedLabels, hall, List.length_finRange]

private theorem length_ge_two {α : Type} {a b : α} {xs : List α}
    (hne : a ≠ b) (ha : a ∈ xs) (hb : b ∈ xs) : 2 ≤ xs.length := by
  match xs with
  | [] | [_] => simp_all
  | _ :: _ :: _ => simp

private theorem length_ge_three {α : Type} {a b c : α} {xs : List α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) : 3 ≤ xs.length := by
  match xs with
  | [] | [_] | [_, _] => simp_all <;> grind
  | _ :: _ :: _ :: _ => simp

theorem count_before {m : Nat} (hm : 3 ≤ m) (C : Code m) (h : Fin m)
    (he : ∀ i, C (.E i)) (hl : C (.O (prev (prev h)))) (hr : C (.O (next h)))
    (hd : C (.O (prev h)) ∨ C (.O h)) :
    m+2 ≤ installedCount C ∧ (4 ≤ m → m+3 ≤ installedCount C) := by
  obtain ⟨hp, hh, np, nh, _, diff⟩ := index_facts hm h
  let odds := installedLabels (fun i => C (.O i))
  have hl' : prev (prev h) ∈ odds := mem_installedLabels hl
  have hr' : next h ∈ odds := mem_installedLabels hr
  obtain ⟨k, hk, hkl, hkr⟩ : ∃ k, k ∈ odds ∧ prev (prev h) ≠ k ∧ next h ≠ k := by
    obtain hd | hd := hd
    · exact ⟨prev h, mem_installedLabels hd, hp, np⟩
    · exact ⟨h, mem_installedLabels hd, hh, nh⟩
  change m+2 ≤ (installedLabels (fun i => C (.E i))).length + odds.length ∧ _
  simp only [installedCount, even_count he]
  have h2 := length_ge_two hkl hl' hk
  constructor
  · omega
  · intro h4
    have h3 := length_ge_three (diff h4) hkl hkr hl' hr' hk
    change m+3 ≤ m + odds.length
    omega

/-- All witnesses and lower bounds arise from the legal history and the last step. -/
theorem first_removal {m : Nat} (hm : 3 ≤ m) {P Q : Code m} (h : Fin m)
    (hist : Prefix P) (move : Step P Q (.E h)) :
    ∃ S : Fin m → Prop, P = assembled S ∧
      (S (prev h) ∨ S h) ∧ S (prev (prev h)) ∧ S (next h) ∧
      m+2 ≤ installedCount P ∧ (4 ≤ m → m+3 ≤ installedCount P) := by
  obtain ⟨d, l, r⟩ := first_removal_odds h hist move
  exact ⟨fun i => P (.O i), prefix_form hist, d, l, r,
    count_before hm P h (prefix_evens hist) l r d⟩
/- An independent finite evaluator on numerical vertex labels. Each signature is
   the increasing list of the installed labels in the closed neighborhood. -/
namespace BoundaryCheck

def row (n : Nat) (installed : List Nat) (v : Nat) : List Nat :=
  (List.range n).filter fun w =>
    installed.contains w &&
      (w == v || (v + 1) % n == w || (w + 1) % n == v)

def table (n : Nat) (installed : List Nat) : List (List Nat) :=
  (List.range n).map (row n installed)

def identifying (n : Nat) (installed : List Nat) : Bool :=
  let rows := table n installed
  rows.all (fun r => !r.isEmpty) && decide rows.Nodup

def changedLabels (n : Nat) (a b : List Nat) : List Nat :=
  (List.range n).filter fun v => a.contains v != b.contains v

/-- Check every state (including the initial one), and the unique changed
    label of each successive move. -/
def replay (n : Nat) (a : List Nat) : List (Nat × List Nat) → Bool
  | [] => identifying n a
  | (v, b) :: more =>
    identifying n a && changedLabels n a b == [v] && replay n b more

theorem sixTables :
    table 6 [0, 1, 2, 3, 4] =
      [[0, 1], [0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [0, 4]] ∧
    table 6 [1, 2, 3, 4] =
      [[1], [1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4]] := by decide

/-- The first two changes install and remove O₂, to exercise a nonmonotone
    odd prefix. The final removal is E₀ and the preceding size is five. -/
theorem sixAttack :
    replay 6 [0, 2, 4]
      [(5, [0, 2, 4, 5]), (5, [0, 2, 4]),
       (1, [0, 1, 2, 4]), (3, [0, 1, 2, 3, 4]), (0, [1, 2, 3, 4])] = true ∧
    changedLabels 6 [0, 1, 2, 3, 4] [1, 2, 3, 4] = [0] ∧
    ([0, 1, 2, 3, 4] : List Nat).length < 3 + 3 := by decide

/-- At m=4 the remote odd labels are 3 and 5. Adding either adjacent
    odd label (1 or 7) then permits removal of 0. Copying the C₆ witness
    using only labels 1 and 3 gives equal signatures at 6 and 7. -/
theorem eightBoundary :
    replay 8 [0, 2, 4, 6]
      [(3, [0, 2, 3, 4, 6]), (5, [0, 2, 3, 4, 5, 6]),
       (1, [0, 1, 2, 3, 4, 5, 6]), (0, [1, 2, 3, 4, 5, 6])] = true ∧
    replay 8 [0, 2, 4, 6]
      [(3, [0, 2, 3, 4, 6]), (5, [0, 2, 3, 4, 5, 6]),
       (7, [0, 2, 3, 4, 5, 6, 7]), (0, [2, 3, 4, 5, 6, 7])] = true ∧
    row 8 [1, 2, 3, 4, 6] 6 = [6] ∧ row 8 [1, 2, 3, 4, 6] 7 = [6] ∧
    identifying 8 [1, 2, 3, 4, 6] = false := by decide

#print axioms sixTables
#print axioms sixAttack
#print axioms eightBoundary

end BoundaryCheck

#check @labels_bijective
#print axioms labels_bijective
#check @closed_numeric
#print axioms closed_numeric
#check @prefix_evens
#print axioms prefix_evens
#check @prefix_form
#print axioms prefix_form
#check @center_choice
#print axioms center_choice
#check @forced_left
#print axioms forced_left
#check @forced_right
#print axioms forced_right
#check @first_removal_odds
#print axioms first_removal_odds
#check @index_facts
#print axioms index_facts
#check @installedLabels_nodup
#print axioms installedLabels_nodup
#check @count_before
#print axioms count_before
#check @first_removal
#print axioms first_removal
#check @BoundaryCheck.sixTables
#check @BoundaryCheck.sixAttack
#check @BoundaryCheck.eightBoundary
end FirstRemoval
