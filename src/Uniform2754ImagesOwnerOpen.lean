import Uniform2754ImagesOpen
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans merkleNodeOf)
noncomputable section
set_option exponentiation.threshold 600
set_option maxHeartbeats 600000
set_option maxRecDepth 5500
section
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

variable (h : Packet → Ans)
structure Saved where
  nonce : Fin 5
  lower : Label
  upper : Label

def save {w : Width} (a : Both w) (t : Fin (rootCount w)) (b c : Bool) (d e : Fin 8) : Saved :=
  let r := rootTickets w t
  let k := pick b r
  ⟨pick c (tickets w k),held (pick b a) k c d,
    labelOf ((pick (!b) a).2 e (pick (!b) r))⟩

def finish (p : Position) (o : Fin 64) (x y : Label) : Ans :=
  let r : Root := ⟨p,o,x,y⟩
  h ⟨r.packet,r.bound⟩

def check (p : Position) (o : Fin 64) (b c : Bool) (x : Label × Label) (d e : Fin 8)
    (v : Saved) : Ans :=
  let lower := joinAt h p (sub o (index b)) c x v.nonce d v.lower
  let i := sub o (index (!b))
  let other := continueAt h p 0 ⟨i.val,by omega⟩ e v.upper
  let r := put b lower other
  finish h p o r.1 r.2

variable (w : Width) (p : Position) (o : Fin 64) (l r : Base)
theorem liftOther (i : Fin 128) (x : Base) (k : Fin (HSize w)) (d : Fin 8)
    (u : valid (menu h w p i x)) :
    continueAt h p 0 ⟨i.val,by omega⟩ d (labelOf ((menu h w p i x).2 d k)) =
      labelOf ((menu h w p i x).2 0 k) := by
  let a := menu h w p i x
  let s := halves p i (ordered (tickets w) a.1) (ordered_once _ _) (by cases w <;> decide)
  exact disclose h s k u.2.2.1 d

theorem restoreOwner (k : Fin (rootCount w)) (b c : Bool) (d e : Fin 8)
    (u : valid (menu h w p (sub o 0) l)) (v : valid (menu h w p (sub o 1) r)) :
    check h p o b c (pick c (pick b (l,r))) d e (save ((both w p o l r).get h) k b c d e) =
      ((owner w p o l r).get h).2 k := by
  let x := menu h w p (sub o 0) l
  let y := menu h w p (sub o 1) r
  have a := halfDone h w p (sub o 0) l (rootTickets w k).1 c d u
  have f := halfDone h w p (sub o 1) r (rootTickets w k).2 c d v
  have g := liftOther h w p (sub o 0) l (rootTickets w k).1 e u
  have j := liftOther h w p (sub o 1) r (rootTickets w k).2 e v
  change check h p o b c _ d e (save (x,y) k b c d e) =
    finish h p o (route (small w) (x.2 0) (rootTickets w k).1)
      (route (small w) (y.2 0) (rootTickets w k).2)
  rw [direct _ _ u.2.2.2,direct _ _ v.2.2.2]
  unfold pick at a f
  cases b <;> simp only [check,save,index,put,pick,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    if_true,if_false,x,y,Function.comp_apply]
  · rw [a,j]
  · rw [f,g]
#print axioms restoreOwner
end
end Uniform2754.Calls.Wire.Opening
