import RetainEmit2752
import RetainSweep2752

namespace RetainPacked2752
open RetainBatch2752
set_option autoImplicit false

deriving instance DecidableEq for State

def stateIndex (x : Output) : Nat :=
  let w := x.2
  let counts := ((w.k*32+w.x)*32+w.y)*32+w.z
  ((counts*4+w.tx)*4+w.ty)*8+w.tz*2+x.1.toNat

structure Entry where
  w : State
  digits : Nat → Nat

def regularList (u b q : Nat) (x : Output) : Batch Output :=
  concat (emitCost u b q x.2 x.1 true (incoming u b q x.2)) (q+1)

def freshList (u b q : Nat) (x : Entry) : Batch Output :=
  concat (emitCost u b q x.w false false x.digits) (q+1)

def ordinaryPrice (u b q : Nat) (F : Price) (x : Output) :=
  add (cost 5 u b q x.2 x.1 true (incoming u b q x.2) F) (q+1)

def freshPrice (u b q : Nat) (F : Price) (x : Entry) :=
  add (cost 5 u b q x.w false false x.digits F) (q+1)

def transition (u b q : Nat) (xs : Batch Output) (ys : Batch Entry) :=
  expand (regularList u b q) xs ++ expand (freshList u b q) ys

theorem transition_eq (F : Price) (u b q : Nat) (xs : Batch Output) (ys : Batch Entry) :
    value (priceAt F) (transition u b q xs ys) =
      value (ordinaryPrice u b q F) xs + value (freshPrice u b q F) ys := by
  simp only [transition, append_eq, expand_eq, regularList, freshList, concat_eq,
    emitCost_eq]
  rfl

def directPlan (u q : Nat) (unit : Nat → Nat) (Y : Nat → Batch Entry) : Plan Output :=
  ⟨stateIndex, 27, unit, fun b xs => transition u b q xs (Y b)⟩

end RetainPacked2752
