import Uniform2754LightStageOneSkip

/-! The guard reads only the zero age slot of the clipped root bank. -/
namespace WarmCore.Intake.Light.Stream
open Token

def bankSample (s : Setup) (W : Occupancy) (a b : Nat) : Samples := fun k i g F G m =>
  let d := a^(s.q-(k+i+g))
  (Bits.part 1024 (W k i g 0 F G 0 * (a + b*large)^(s.q-(k+i+g))) m + (d-1))/d

def bankGuard (s : Setup) (W : Occupancy) (l i : Nat) :=
  let a := (Setup.age s.u 1).1
  let b := (Setup.age s.u 1).2
  (List.range (s.q-l-i+1)).all fun g =>
    (List.range (min i 1+1)).all fun F =>
      (List.range (min g 1+1)).all fun G =>
        decide (W l i g 0 F G 0 * (a + b*1)^(s.q-(l+i+g)) < large) &&
          (decide (9 < l) ||
            decide (skipDot (bankSample s W a b) l i g F G (bounds (s.stage 1) l) + 2^500 ≤ large))

def rootSlots (s : Setup) := clip s.late (Flow.memo (rank0Fast s))

theorem rootSlots_eq (s : Setup) : rootSlots s = s.state 1 := by
  rw [rootSlots, Flow.memo_eq, state_one_fast]

def slotSquare (s : Setup) : Bool :=
  (List.range (min s.q 9 + 1)).all fun l =>
    (List.range (min (s.q-l) 9 + 1)).all fun i => bankGuard s (rootSlots s) l i

theorem slotSquare_eq (s : Setup) : slotSquare s = squareGuard s 1 (s.state 1) := by
  rw [← squareFast_eq, ← squareSkip_eq, slotSquare, rootSlots_eq]
  rfl

#print axioms slotSquare_eq
end WarmCore.Intake.Light.Stream
