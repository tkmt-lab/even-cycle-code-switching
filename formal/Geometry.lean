import Std

namespace R096.ThreeHole

/-- A half-open interval of length m contains at most one lift of each residue. -/
private theorem sameLift {m low x y : Int}
    (hx : low ≤ x ∧ x < low + m) (hy : low ≤ y ∧ y < low + m)
    (h : x % m = y % m) : x = y := by
  have shifted : (x-low) % m = (y-low) % m := by
    rw [Int.sub_emod x low, Int.sub_emod y low, h]
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ x-low) (by omega),
      Int.emod_eq_of_lt (by omega : 0 ≤ y-low) (by omega)] at shifted
  omega

private theorem residuesNodup (m low : Int) (xs : List Int)
    (hd : xs.Nodup) (bounds : ∀ z ∈ xs, low ≤ z ∧ z < low + m) :
    (xs.map (fun z => z % m)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hh
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hh
      have eq := sameLift (bounds y (List.mem_cons_of_mem x hy))
        (bounds x List.mem_cons_self) he
      exact hd.1 (eq ▸ hy)
    · exact ih hd.2 (fun z hz => bounds z (List.mem_cons_of_mem x hz))

private theorem sixInInterval {P : Int → Prop} {m : Int} (low : Int) (xs : List Int)
    (n : xs.length = 6) (present : ∀ z ∈ xs, P z)
    (bounds : ∀ z ∈ xs, low ≤ z ∧ z < low + m) (distinct : xs.Nodup) :
    ∃ l : List Int, l.length = 6 ∧ (l.map (fun z => z % m)).Nodup ∧ ∀ z ∈ l, P z :=
  ⟨xs, n, residuesNodup m low xs distinct bounds, present⟩

private theorem chooseMiddle {P : Int → Prop} {x : Int} (h : P (x-1) ∨ P x) :
    ∃ y, P y ∧ x-1 ≤ y ∧ y ≤ x := by
  rcases h with h | h
  · exact ⟨x-1, h, by omega, by omega⟩
  · exact ⟨x, h, by omega, by omega⟩

/-- For each displayed list check presence, the common interval, and all pairwise inequalities. -/
local macro "checkSix" : tactic =>
  `(tactic| (
    first
    | (intro z hz
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
       rcases hz with h | h | h | h | h | h <;> subst z <;> first | assumption | omega)
    | (simp [List.Nodup, List.Pairwise] <;> omega)))

/-- The last gap is long, or all three original gaps equal three.
All witnesses are lifts relative to the given origin t. -/
theorem sixOnGaps (t a b c : Int) (P : Int → Prop)
    (ha : 0 < a) (hb : 0 < b) (hgap : 4 ≤ c ∨ (a = 3 ∧ b = 3 ∧ c = 3))
    (rules : ∀ x ∈ [t, t+a, t+a+b], P (x-2) ∧ P (x+1) ∧ (P (x-1) ∨ P x))
    (adjA : a = 1 → P t) (adjB : b = 1 → P (t+a)) :
    ∃ l : List Int, l.length = 6 ∧ (l.map (fun z => z % (a+b+c))).Nodup ∧ ∀ z ∈ l, P z := by
  obtain ⟨left₀, right₀, middle₀⟩ := rules t (by simp)
  obtain ⟨left₁, right₁, middle₁⟩ := rules (t+a) (by simp)
  obtain ⟨left₂, right₂, middle₂⟩ := rules (t+a+b) (by simp)
  obtain ⟨u, pu, ulo, uhi⟩ := chooseMiddle middle₀
  obtain ⟨v, pv, vlo, vhi⟩ := chooseMiddle middle₁
  obtain ⟨w, pw, wlo, whi⟩ := chooseMiddle middle₂
  rcases hgap with hc | ⟨ha3, hb3, hc3⟩
  · -- In the interval [t-2,t+a+b+1], forced labels can coincide only across distance three.
    by_cases ha3 : a = 3
    · by_cases hb3 : b = 3
      · apply sixInInterval (t-2) [t-2,t+1,t+a+1,t+a+b+1,u,w] rfl <;> checkSix
      · apply sixInInterval (t-2) [t-2,t+1,t+a+1,t+a+b-2,t+a+b+1,u] rfl <;> checkSix
    · by_cases hb3 : b = 3
      · apply sixInInterval (t-2) [t-2,t+1,t+a-2,t+a+1,t+a+b+1,w] rfl <;> checkSix
      · by_cases hab3 : a+b = 3
        · by_cases ha1 : a = 1
          · have mid := adjA ha1
            apply sixInInterval (t-2) [t-2,t+1,t+a-2,t+a+1,t+a+b+1,t] rfl <;> checkSix
          · have mid := adjB (by omega)
            apply sixInInterval (t-2) [t-2,t+1,t+a-2,t+a+1,t+a+b+1,t+a] rfl <;> checkSix
        · apply sixInInterval (t-2) [t-2,t+1,t+a-2,t+a+1,t+a+b-2,t+a+b+1] rfl <;> checkSix
  · -- In period nine there are three forced right endpoints and three disjoint middle choices.
    apply sixInInterval (t-1) [t+1,t+a+1,t+a+b+1,u,v,w] rfl <;> checkSix

end R096.ThreeHole
