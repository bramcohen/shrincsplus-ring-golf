import Uniform2754ImagesJoin
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans merkleNodeOf)
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 5500
set_option exponentiation.threshold 600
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
