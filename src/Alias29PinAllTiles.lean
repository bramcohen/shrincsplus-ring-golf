import Alias29PinAllMass4
import Alias29Specialize
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
variable (k j : ℕ) (b : Fin 11)
open _root_.Alias29.CDF _root_.Alias29.Transform
theorem cntEq9 (b : ℕ) (m : Quad) (h : ∀ i, m i ≤ 9) :
    cnt b (m 0) (m 1) (m 2) (m 3) = countAt (Paths.packed b) m := by
  have x := h 0; have y := h 1
  simp only [cnt,countAt,Nat.mul_eq_zero,or_assoc]
  split
  · rfl
  · unfold chunk
    rw [subword _ _ _ (by omega)]
    have e : idx (fun i => m i-1) =
        (m 0-1+17*(m 1-1)) + 289*((m 2-1)+17*(m 3-1)) := by unfold idx; ring
    rw [e]
def tile4 (b x y z w : ℕ) (r : Run) :=
  slots8 r * specialized b 1 x y z w {r.atom 1 with copies := 1,stay := 0}
theorem tileEq4 (b : ℕ) (t : Quad) (h : ∀ i,t i≤9) (r : Run) :
    tile4 b (t 0) (t 1) (t 2) (t 3) r = raw4 b t r := by
  have e : tuple4 (t 0) (t 1) (t 2) (t 3)=t := by funext i;fin_cases i <;> rfl
  let a := r.atom 1
  let u := restrictTo b a t
  have hu : ∀ i,u i≤9 := by
    intro i
    unfold u restrictTo
    split
    · exact h i
    unfold cap;split_ifs <;> decide
  rw [tile4,specialized_eq,fastRow,raw4,oneCount]
  simp only [e,Choice.run,pow_zero,mul_one]
  change slots8 r * (if Paths.visits b a t then cnt b (u 0) (u 1) (u 2) (u 3) else 0) = _
  rw [cntEq9 _ _ hu]
  rfl
def pieces4 (b x y z w : ℕ) :=
  let f := tile4 b x y z w
  ((still4.map f).sum,f (.initial 4),(new4.map f).sum,(thru4.map f).sum)
theorem piecesEq4 (b : ℕ) (t : Quad) (h : ∀ i,t i≤9) :
    pieces4 b (t 0) (t 1) (t 2) (t 3) = block4 b t := by
  have e := funext (tileEq4 b t h)
  rw [pieces4,e]
  rfl
#print axioms piecesEq4
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
