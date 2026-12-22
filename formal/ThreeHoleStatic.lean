import Counting
import Local
import Geometry

namespace R096.ThreeHole

private theorem nextTurn {m : Nat} (hm : 0 < m) (x : Int) :
    idx m hm (x + (m : Int)) = idx m hm x := by
  apply Fin.ext
  simp [idx]

/-- Choose the first hole immediately after a gap of length at least four
when one exists. Lift earlier indices by one original turn when crossing zero. -/
private theorem arrange {m : Nat} (hm : 9 ≤ m) (s : Code m)
    (i j k : Fin m) (hij : i.val < j.val) (hjk : j.val < k.val)
    (hi : s (i,false) = false) (hj : s (j,false) = false) (hk : s (k,false) = false) :
    ∃ t a b c : Int, 0 < a ∧ 0 < b ∧ a+b+c = (m : Int) ∧
      (4 ≤ c ∨ (a = 3 ∧ b = 3 ∧ c = 3)) ∧
      ∀ x ∈ [t, t+a, t+a+b], s (idx m (by omega) x,false) = false := by
  let I : Int := i.val
  let J : Int := j.val
  let K : Int := k.val
  let M : Int := m
  have hIJ : I < J := by dsimp [I,J]; omega
  have hJK : J < K := by dsimp [J,K]; omega
  have hw : K < I + M := by dsimp [I,K,M]; omega
  have hM : 9 ≤ M := by dsimp [M]; omega
  have si : s (idx m (by omega) I,false) = false := by simpa [I] using hi
  have sj : s (idx m (by omega) J,false) = false := by simpa [J] using hj
  have sk : s (idx m (by omega) K,false) = false := by simpa [K] using hk
  by_cases g₁ : 4 ≤ J-I
  · refine ⟨J, K-J, I+M-K, J-I, by omega, by omega, by dsimp [M]; omega, Or.inl g₁, ?_⟩
    rw [show J+(K-J) = K by omega, show K+(I+M-K) = I+M by omega]
    simp [M, nextTurn, sj, sk, si]
  by_cases g₂ : 4 ≤ K-J
  · refine ⟨K, I+M-K, J-I, K-J, by omega, by omega, by dsimp [M]; omega, Or.inl g₂, ?_⟩
    rw [show K+(I+M-K) = I+M by omega, show I+M+(J-I) = J+M by omega]
    simp [M, nextTurn, sk, si, sj]
  · refine ⟨I, J-I, K-J, I+M-K, by omega, by omega, by dsimp [M]; omega, ?_, ?_⟩
    · omega
    · rw [show I+(J-I) = J by omega, show J+(K-J) = K by omega]
      simp [si, sj, sk]

/-- Distinct residues give distinct original cell indices, including negative lifts. -/
private theorem mapIndices {m : Nat} (hm : 0 < m) (l : List Int)
    (h : (l.map (fun z => z % (m : Int))).Nodup) : (l.map (idx m hm)).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro hx
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx
    apply h.1
    refine List.mem_map.mpr ⟨y, hy, ?_⟩
    simpa only [idx_val] using congrArg (fun i : Fin m => (i.val : Int)) hyx

end R096.ThreeHole

namespace R096
open ThreeHole

/-- Every identifying placement with exactly three missing even labels on
a cycle of length at least eighteen contains six distinct odd labels. -/
theorem threeHoleStatic (m : Nat) (s : R096.Code m) (hm : 9 ≤ m)
    (hs : R096.identifies s = true) (hh : R096.holes s = 3) :
    6 ≤ R096.total (fun i : Fin m => R096.bit (s (i,true))) := by
  obtain ⟨i,j,k,hij,hjk,hi,hj,hk⟩ := threeIndices s hh
  obtain ⟨t,a,b,c,ha,hb,perimeter,gap,absent⟩ := ThreeHole.arrange hm s i j k hij hjk hi hj hk
  let P := fun x : Int => s (idx m (by omega) x,true) = true
  have rules (x : Int) (hx : x ∈ [t,t+a,t+a+b]) :=
    localRules hm s hs x (absent x hx)
  have adjA (h : a = 1) : P t := by
    apply (rules t (by simp)).2.2.2
    exact absent _ (by simp [h])
  have adjB (h : b = 1) : P (t+a) := by
    apply (rules (t+a) (by simp)).2.2.2
    exact absent _ (by simp [h])
  obtain ⟨l,hl,hn,hp⟩ := sixOnGaps t a b c P ha hb gap
    (fun x hx => ⟨(rules x hx).1,(rules x hx).2.1,(rules x hx).2.2.1⟩) adjA adjB
  rw [perimeter] at hn
  have bound := countWitnesses s (l.map (idx m (by omega))) (ThreeHole.mapIndices _ l hn) (by
    intro i hi
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hi
    exact hp z hz)
  simpa [hl] using bound

end R096

#check (R096.threeHoleStatic : ∀ (m : Nat) (s : R096.Code m), 9 ≤ m →
  R096.identifies s = true → R096.holes s = 3 →
  6 ≤ R096.total (fun i : Fin m => R096.bit (s (i,true))))
#print axioms R096.threeHoleStatic
