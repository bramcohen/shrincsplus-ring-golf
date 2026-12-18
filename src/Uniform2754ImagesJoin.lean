import Uniform2754ImagesOpen
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans merkleNodeOf)
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 5500
set_option exponentiation.threshold 600
variable (h : Packet → Ans)
def pick {A : Type} (b : Bool) (x : A × A) := if b then x.2 else x.1
def index (b : Bool) : Fin 2 := if b then 1 else 0
def put (b : Bool) (x y : Label) := if b then (y,x) else (x,y)
def joinAt (p : Position) (i : Fin 128) (b : Bool) (x : Label × Label)
    (n : Fin 5) (d : Fin 8) (v : Label) :=
  let a := rebuild h (quarter p (children i (index b)) n x.1 x.2)
  let c := continueAt h p 1 (children i (index (!b))) d v
  let z := put b a c
  rebuild h (half p i z.1 z.2)

variable (w : Width) (p : Position) (i : Fin 128) (x : Base)
def menu := (halfTree w p i x.1 x.2).get h
def valid {w : Width} (u : Side w) := sound u.1.1 ∧ sound u.1.2 ∧ sound u.2
def held {w : Width} (a : Side w) (t : Fin (HSize w)) (b : Bool) (d : Fin 8) :=
  labelOf (pick (!b) a.1 d (pick (!b) (tickets w t)))

theorem halfDone (k : Fin (HSize w)) (b : Bool) (d : Fin 8)
    (u : valid (menu h w p i x)) :
    joinAt h p i b (pick b x) (pick b (tickets w k)) d (held (menu h w p i x) k b d) =
      labelOf ((menu h w p i x).2 0 k) := by
  let a := menu h w p i x
  let f := quarters p (children i 0) x.1.1 x.1.2
  let g := quarters p (children i 1) x.2.1 x.2.2
  let s := halves p i (ordered (tickets w) a.1) (ordered_once _ _) (by cases w <;> decide)
  have e : rebuild h (s.pair k) = labelOf (a.2 0 k) := replay h s k u.2.2.1
  have a1 : rebuild h (quarter p (children i 0) (tickets w k).1 x.1.1 x.1.2) =
      labelOf (a.1.1 0 (tickets w k).1) := replay h f _ u.1.1
  have a2 : rebuild h (quarter p (children i 1) (tickets w k).2 x.2.1 x.2.2) =
      labelOf (a.1.2 0 (tickets w k).2) := replay h g _ u.2.1.1
  have b1 : continueAt h p 1 (children i 0) d (labelOf (a.1.1 d (tickets w k).1)) =
      labelOf (a.1.1 0 (tickets w k).1) := disclose h f _ u.1.1 d
  have b2 : continueAt h p 1 (children i 1) d (labelOf (a.1.2 d (tickets w k).2)) =
      labelOf (a.1.2 0 (tickets w k).2) := disclose h g _ u.2.1.1 d
  change rebuild h (half p i (ordered (tickets w) a.1 k).1 (ordered (tickets w) a.1 k).2) = _ at e
  rw [ordered_eq _ _ u.1.2 u.2.1.2] at e
  change joinAt h p i b _ _ d (held a k b d) = _
  cases b <;> simp only [joinAt,held,pick,index,put,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_false,if_true,a1,a2,b1,b2] <;> exact e
#print axioms halfDone
end
end Uniform2754.Calls.Wire.Opening
