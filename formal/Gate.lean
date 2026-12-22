import Std

/-! Radius-one identification and one-sensor reconfiguration on labelled even cycles.
The two vertices of cell i carry labels 2*i and 2*i+1. Only the final
classification takes combinatorial hypotheses. -/
namespace R096
set_option autoImplicit false

abbrev Vertex (m : Nat) := Fin m × Bool
abbrev Code (m : Nat) := Vertex m → Bool

def label {m : Nat} (v : Vertex m) : Nat :=
  2 * v.1.val + (if v.2 then 1 else 0)

def closed {m : Nat} (u v : Vertex m) : Bool :=
  let a := label u
  let b := label v
  a == b || (a + 1) % (2*m) == b || (b + 1) % (2*m) == a

def vertices (m : Nat) : List (Vertex m) :=
  (List.finRange m).flatMap fun i => [(i, false), (i, true)]

/-- The identifying set N[v] ∩ S, retaining the original sensor labels. -/
def trace {m : Nat} (s : Code m) (v : Vertex m) : List (Vertex m) :=
  (vertices m).filter fun u => s u && closed v u

def identifies {m : Nat} (s : Code m) : Bool :=
  (vertices m).all fun v =>
    !(trace s v).isEmpty && (vertices m).all fun w =>
      v == w || trace s v != trace s w

def E (m : Nat) : Code m := fun v => !v.2
def O (m : Nat) : Code m := fun v => v.2

/-- Sum once over every cell, splitting off its first element. -/
def total : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _+1, f => f 0 + total (fun i => f i.succ)

def bit (b : Bool) : Nat := if b then 1 else 0
def delta (a b : Bool) : Nat := if a = b then 0 else 1

def size {m : Nat} (s : Code m) : Nat :=
  total fun i => bit (s (i,false)) + bit (s (i,true))

def holes {m : Nat} (s : Code m) : Nat :=
  total fun i => bit (!s (i,false))

/-- Cardinality of the symmetric difference of two labelled configurations. -/
def dist {m : Nat} (s t : Code m) : Nat :=
  total fun i => delta (s (i,false)) (t (i,false)) + delta (s (i,true)) (t (i,true))

def Move {m : Nat} (s t : Code m) : Prop := dist s t = 1

def allowed {m : Nat} (k : Nat) (s : Code m) : Prop :=
  identifies s = true ∧ size s ≤ m + k

/-- t = 0 and t = n are both subject to the same legality and capacity test.
Only indices up to n are used, so the extension of s after n is immaterial. -/
structure Path (m k n : Nat) (s : Nat → Code m) : Prop where
  start : s 0 = E m
  finish : s n = O m
  states : ∀ t : Fin (n+1), allowed k (s t.val)
  moves : ∀ t : Fin n, Move (s t.val) (s (t.val+1))

def Route (m k n : Nat) : Prop := ∃ s, Path m k n s

theorem total_const (m c : Nat) : total (m := m) (fun _ => c) = c*m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [total, ih, Nat.mul_succ, Nat.add_comm]

private theorem total_bound {m : Nat} (f g h : Fin m → Nat)
    (p : ∀ i, f i ≤ g i + h i) : total f ≤ total g + total h := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have ht := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
      (fun i => p i.succ)
    have hz := p 0
    simp only [total]
    omega

private theorem delta_triangle (a b c : Bool) : delta a c ≤ delta a b + delta b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem triangle {m : Nat} (s t u : Code m) : dist s u ≤ dist s t + dist t u := by
  apply total_bound
  intro i
  have he := delta_triangle (s (i,false)) (t (i,false)) (u (i,false))
  have ho := delta_triangle (s (i,true)) (t (i,true)) (u (i,true))
  omega

theorem dist_EO (m : Nat) : dist (E m) (O m) = 2*m := total_const m 2

theorem size_E (m : Nat) : size (E m) = m := by
  change total (m := m) (fun _ => 1) = m
  rw [total_const, Nat.one_mul]

theorem size_O (m : Nat) : size (O m) = m := by
  change total (m := m) (fun _ => 1) = m
  rw [total_const, Nat.one_mul]

private theorem dist_self {m : Nat} (s : Code m) : dist s s = 0 := by
  simp [dist, delta, total_const]

/-- Every route has at least 2m moves, even if sensors are toggled repeatedly. -/
theorem length_lower {m k n : Nat} {s : Nat → Code m} (p : Path m k n s) : 2*m ≤ n := by
  have prefixBound (t : Nat) (ht : t ≤ n) : dist (s 0) (s t) ≤ t := by
    induction t with
    | zero => simp [dist_self]
    | succ t ih =>
      have a := ih (by omega)
      have b := triangle (s 0) (s t) (s (t+1))
      have c : dist (s t) (s (t+1)) = 1 := p.moves ⟨t, by omega⟩
      omega
  have h := prefixBound n (Nat.le_refl n)
  rwa [p.start, p.finish, dist_EO] at h

private theorem lost_even (a b : Bool) : bit (!b) ≤ bit (!a) + delta a b := by
  cases a <;> cases b <;> decide

theorem holes_bound {m : Nat} (s t : Code m) : holes t ≤ holes s + dist s t := by
  apply total_bound
  intro i
  have a := lost_even (s (i,false)) (t (i,false))
  omega

theorem holes_step {m : Nat} {s t : Code m} (h : Move s t) :
    holes t ≤ holes s + 1 ∧ holes s ≤ holes t + 1 := by
  have symm : ∀ a b : Bool, delta a b = delta b a := by decide
  have rev : dist t s = dist s t := by
    apply congrArg (total (m := m))
    funext i
    rw [symm (t (i,false)) (s (i,false)), symm (t (i,true)) (s (i,true))]
  have a := holes_bound s t
  have b := holes_bound t s
  unfold Move at h
  omega

private theorem firstThree (f : Nat → Nat) (n : Nat) (h0 : f 0 = 0)
    (hstep : ∀ i, i < n → f (i+1) ≤ f i + 1) (hn : 3 ≤ f n) :
    ∃ i, i < n ∧ f i = 2 ∧ f (i+1) = 3 ∧ ∀ j, j ≤ i → f j < 3 := by
  induction n using Nat.strongRecOn
  rename_i n ih
  by_cases early : ∃ j, j < n ∧ 3 ≤ f j
  · obtain ⟨j, hj, h3⟩ := early
    obtain ⟨i, hi, a, b, c⟩ := ih j hj (fun k hk => hstep k (Nat.lt_trans hk hj)) h3
    exact ⟨i, Nat.lt_trans hi hj, a, b, c⟩
  · cases n with
    | zero => omega
    | succ k =>
      have small (j : Nat) (hj : j ≤ k) : f j < 3 :=
        Nat.lt_of_not_ge (fun h => early ⟨j, by omega, h⟩)
      have h1 := hstep k (Nat.lt_succ_self k)
      have h2 := small k (Nat.le_refl k)
      exact ⟨k, Nat.lt_succ_self k, by omega, by omega, small⟩

theorem first_three_holes {m k n : Nat} {s : Nat → Code m} (hm : 3 ≤ m) (p : Path m k n s) :
    ∃ i, i < n ∧ holes (s i) = 2 ∧ holes (s (i+1)) = 3 ∧ ∀ j, j ≤ i → holes (s j) < 3 := by
  apply firstThree (fun t => holes (s t)) n
  · rw [p.start]
    exact (total_const m 0).trans (Nat.zero_mul m)
  · intro i hi
    exact (holes_step (p.moves ⟨i, hi⟩)).1
  · rw [p.finish]
    change 3 ≤ total (m := m) (fun _ => 1)
    rwa [total_const, Nat.one_mul]

/-- A local witness at surplus 3. Both configurations have actual radius-one
identification and the cap is measured on their own cycle. -/
def Gate (m : Nat) : Prop := ∃ a b : Code m,
  allowed 3 a ∧ allowed 3 b ∧ Move a b ∧ holes a = 2 ∧ holes b = 3

def candidate (m : Nat) : Nat := if m = 3 then 2 else if m ≤ 8 then 3 else 4

def SmallLower : Prop :=
  ∀ m, 4 ≤ m → m ≤ 8 → ∀ k n, k < candidate m → ¬ Route m k n

/-- A hypothetical local obstruction on a long cycle survives compression to
some representative. Compression of an entire route is not required. -/
def Truncation : Prop :=
  ∀ m, 27 < m → Gate m → ∃ r, 9 ≤ r ∧ r ≤ 27 ∧ Gate r

def RepLower : Prop := ∀ r, 9 ≤ r → r ≤ 27 → ¬ Gate r

def Construction : Prop := ∀ m, 4 ≤ m → Route m (candidate m) (2*m)

/-- Lexicographic optimality: an attaining path, a peak lower bound on all
routes of all lengths, and a length lower bound at the attained peak. -/
def Optimum (m k n : Nat) : Prop :=
  Route m k n ∧ (∀ k' n', Route m k' n' → k ≤ k') ∧ (∀ n', Route m k n' → n ≤ n')

section Checks

private def ofLabels {m : Nat} (labels : List Nat) : Code m := fun v => labels.contains (label v)

/-- C6: +1, +3, −0, +5, −2, −4, starting at {0,2,4}. -/
private def six : Nat → Code 3
  | 0 => E 3
  | 1 => ofLabels [0,1,2,4]
  | 2 => ofLabels [0,1,2,3,4]
  | 3 => ofLabels [1,2,3,4]
  | 4 => ofLabels [1,2,3,4,5]
  | 5 => ofLabels [1,3,4,5]
  | _ => O 3

theorem six_path : Route 3 2 6 := by
  refine ⟨six, rfl, rfl, ?_, ?_⟩
  · unfold allowed
    decide
  · unfold Move
    decide

-- Restore the deleted even vertex 0 once, then delete it again.
private def detour (t : Nat) : Code 3 :=
  if t ≤ 3 then six t else six (t-2)

theorem six_detour : Route 3 2 8 := by
  refine ⟨detour, rfl, rfl, ?_, ?_⟩
  · unfold allowed
    decide
  · unfold Move
    decide

example : (holes (detour 3), holes (detour 4), holes (detour 5)) = (1,0,1) := by decide

-- Cap 1 already fails on this route at time 2.
example : ¬ allowed 1 (six 2) := by unfold allowed; decide

-- Wraparound 5–0 is essential to the actual labelled trace at 5.
example : (trace (E 3) (⟨2, by decide⟩, true)).map label = [0,4] := by decide
example : identifies (E 2) = false := by decide
example : identifies (E 4) && identifies (O 4) := by decide
example : (candidate 3, candidate 4, candidate 8, candidate 9) = (2,3,3,4) := by decide

-- Both states identify, but doing +1 and +3 in a single move is forbidden.
example : identifies (six 0) && identifies (six 2) := by decide
example : ¬ Move (six 0) (six 2) := by unfold Move; decide
example : ¬ Move (six 1) (six 3) := by unfold Move; decide
example : ¬ Move (E 3) (E 3) := by unfold Move; decide

-- A genuine one-vertex deletion can destroy coverage.
example : Move (E 3) (ofLabels [2,4]) := by unfold Move; decide
example : identifies (ofLabels (m := 3) [2,4]) = false := by decide

-- A surplus-1 local 2→3 edge exists on C6, regardless of reachability from E.
theorem six_local : ∃ a b : Code 3,
    allowed 1 a ∧ allowed 1 b ∧ Move a b ∧ holes a = 2 ∧ holes b = 3 := by
  refine ⟨ofLabels [0,1,3,5], O 3, ?_⟩
  unfold allowed Move
  decide

private abbrev PairBits := Bool × Bool
private abbrev SixBits := PairBits × PairBits × PairBits
private def unpack (x : SixBits) : Code 3 := fun (i,odd) =>
  let pair := match i.val with | 0 => x.1 | 1 => x.2.1 | _ => x.2.2
  if odd then pair.2 else pair.1
private def pack (s : Code 3) : SixBits :=
  let pair (i : Fin 3) := (s (i,false), s (i,true))
  (pair 0, pair 1, pair 2)

private theorem unpack_pack (s : Code 3) : unpack (pack s) = s := by
  funext v
  obtain ⟨⟨i,hi⟩, b⟩ := v
  match i with
  | 0 | 1 | 2 => cases b <;> rfl
  | n+3 => omega

private def containsE (s : Code 3) : Prop := ∀ i : Fin 3, s (i,false) = true

/-- A closed set of states at capacity four: any reachable state contains E.
Enumerate six bits on each side, then transport the check to arbitrary codes. -/
private theorem six_closed (s t : Code 3) (cap : size s ≤ 4) (hs : containsE s)
    (move : Move s t) (legal : allowed 1 t) : containsE t := by
  have checked : ∀ x y : SixBits, size (unpack x) ≤ 4 → containsE (unpack x) →
      Move (unpack x) (unpack y) → allowed 1 (unpack y) → containsE (unpack y) := by
    unfold containsE Move allowed
    simp only [Prod.forall]
    decide
  have h := checked (pack s) (pack t)
  rw [unpack_pack, unpack_pack] at h
  exact h cap hs move legal

theorem six_peak_lower {k n : Nat} {s : Nat → Code 3} (p : Path 3 k n s) : 2 ≤ k := by
  apply Nat.le_of_not_gt
  intro hk
  have bound (i : Nat) (hi : i ≤ n) : allowed 1 (s i) := by
    obtain ⟨ok, cap⟩ := p.states ⟨i, by omega⟩
    exact ⟨ok, by dsimp at cap; omega⟩
  have inv (i : Nat) (hi : i ≤ n) : containsE (s i) := by
    induction i with
    | zero => rw [p.start]; intro j; rfl
    | succ i ih =>
      have hi' : i ≤ n := by omega
      exact six_closed _ _ (bound i hi').2 (ih hi') (p.moves ⟨i, by omega⟩) (bound _ hi)
  have last := inv n (Nat.le_refl n) (0 : Fin 3)
  rw [p.finish] at last
  contradiction

theorem six_optimum : Optimum 3 2 6 :=
  ⟨six_path, fun _ _ ⟨_, p⟩ => six_peak_lower p, fun _ ⟨_, p⟩ => length_lower p⟩

end Checks

theorem classification (small : SmallLower) (cut : Truncation) (reps : RepLower)
    (upper : Construction) (m : Nat) (hm : 3 ≤ m) : Optimum m (candidate m) (2*m) := by
  by_cases three : m = 3
  · subst m
    exact six_optimum
  have hm4 : 4 ≤ m := by omega
  refine ⟨upper m hm4, ?_, ?_⟩
  · intro k n route
    apply Nat.le_of_not_gt
    intro below
    by_cases short : m ≤ 8
    · exact small m hm4 short k n below route
    · have hm3 : m ≠ 3 := by omega
      simp [candidate, short, hm3] at below
      have hk : k ≤ 3 := by omega
      obtain ⟨s, p⟩ := route
      obtain ⟨i, hi, ha, hb, _⟩ := first_three_holes hm p
      have widen (t : Nat) (ht : t ≤ n) : allowed 3 (s t) := by
        obtain ⟨legal, cap⟩ := p.states ⟨t, by omega⟩
        exact ⟨legal, by dsimp at cap; omega⟩
      have g : Gate m := ⟨_, _, widen i (by omega), widen (i+1) (by omega),
        p.moves ⟨i,hi⟩, ha, hb⟩
      by_cases rep : m ≤ 27
      · exact reps m (by omega) rep g
      · obtain ⟨r, hlo, hhi, hr⟩ := cut m (by omega) g
        exact reps r hlo hhi hr
  · rintro n ⟨s, p⟩
    exact length_lower p

#print axioms dist_EO
#print axioms size_E
#print axioms size_O
#print axioms holes_step
#print axioms first_three_holes
#print axioms length_lower
#print axioms classification
#print axioms six_path
#print axioms six_detour
#print axioms six_local
#print axioms six_optimum

end R096
