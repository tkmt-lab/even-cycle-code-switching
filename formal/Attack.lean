import Gate

namespace R096.ThreeHole.Attack

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-! Holes at cells 0, 1, 2 give ordered gaps (1,1,7) on the original
cycle and (1,1,4) on the representative. Offsets are numbered 0…3 for
−2, −1, 0, +1. The map keeps the first four cells and the two seam cells. -/

def liftCell (i : Fin 6) : Fin 9 :=
  ⟨if i.val < 4 then i.val else i.val + 3, by split <;> omega⟩

def occurrence (m : Nat) (hm : 2 ≤ m) (h : Fin 3) (d : Fin 4) : Fin m :=
  ⟨(h.val + m - 2 + d.val) % m, Nat.mod_lt _ (by omega)⟩

theorem allTwelve :
    ∀ (h : Fin 3) (d : Fin 4),
      liftCell (occurrence 6 (by decide) h d) = occurrence 9 (by decide) h d := by
  decide

def sensor18 : Code 9 := fun (i, parity) =>
  if parity then decide (i.val < 4 ∨ 7 ≤ i.val) else decide (3 ≤ i.val)

def sensor12 : Code 6 := fun (i, parity) =>
  if parity then true else decide (3 ≤ i.val)

theorem liftPlacement :
    ∀ (j : Fin 6) (p : Bool), sensor18 (liftCell j, p) = sensor12 (j, p) := by
  decide

private def oddLabels {m : Nat} (s : Code m) : List Nat :=
  ((vertices m).filter fun v => v.2 && s v).map label

theorem physicalLabels :
    oddLabels sensor12 = [1,3,5,7,9,11] ∧
    (List.finRange 6).map (fun i => label (liftCell i, true)) = [1,3,5,7,15,17] ∧
    oddLabels sensor18 = [1,3,5,7,15,17] := by decide

theorem bothTight :
    identifies sensor18 = true ∧ holes sensor18 = 3 ∧
    total (fun i => bit (sensor18 (i,true))) = 6 ∧
    identifies sensor12 = true ∧ holes sensor12 = 3 ∧
    total (fun i => bit (sensor12 (i,true))) = 6 := by decide

def removeOne : Code 9 := fun v => sensor18 v && (label v != 1)

theorem emptyTraceAfterRemoval :
    holes removeOne = 3 ∧ total (fun i => bit (removeOne (i,true))) = 5 ∧
    trace removeOne (0,true) = [] ∧ identifies removeOne = false := by decide

/-- At half-perimeter eight the general bound fails. -/
def sensor16 : Code 8 := fun (i, parity) =>
  if parity then [0,1,3,4,6].contains i.val else ![0,2,5].contains i.val

theorem belowThreshold :
    identifies sensor16 = true ∧ holes sensor16 = 3 ∧
    total (fun i => bit (sensor16 (i,true))) = 5 := by decide

end R096.ThreeHole.Attack

#print axioms R096.ThreeHole.Attack.allTwelve
#print axioms R096.ThreeHole.Attack.liftPlacement
#print axioms R096.ThreeHole.Attack.physicalLabels
#print axioms R096.ThreeHole.Attack.bothTight
#print axioms R096.ThreeHole.Attack.emptyTraceAfterRemoval

#print axioms R096.ThreeHole.Attack.belowThreshold
