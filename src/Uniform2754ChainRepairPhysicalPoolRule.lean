import Uniform2754ChainRepairPhysicalFlow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open Wide.Repair.Hybrid

inductive Lane where
| centered | a | b | c | d | none
deriving DecidableEq, Repr

inductive Operation where
| idle | early | late | follows | leaves | joins | arrives
deriving DecidableEq, Repr

def Operation.starts : Operation → Bool
| .follows | .leaves => true
| _ => false

def Operation.finishes : Operation → Bool
| .follows | .joins => true
| _ => false

def Operation.fresh : Operation → Bool
| .arrives | .joins => true
| _ => false

def Operation.tags : Operation → Bool
| .early | .late => true
| _ => false

def Operation.agrees (u : Operation) (p : Lane) : Prop :=
  (u.finishes=true ↔ p=.centered) ∧ (p=.a → u=.idle)

instance (u : Operation) (p : Lane) : Decidable (u.agrees p) :=
  by unfold Operation.agrees;infer_instance

def Operation.uses (u : Operation) (p y : Lane) := u≠.idle ∧ p=y

def Operation.advances (u : Operation) (last : Bool) (p : Lane) : Lane :=
  match u with
  | .early | .arrives | .joins => .a
  | .late => .b
  | .leaves | .follows => .centered
  | .idle => match p with
    | .a => .b
    | .b => if last then .b else .c
    | .c | .d => .d
    | _ => .none

def takeBit (k : Prop) [Decidable k] := if k then 1 else 0

def Operation.skipBit (u : Operation) (p y : Lane) :=
  takeBit (u≠.idle ∧ p=y)

def Operation.linked (u : Operation) (p : Lane) :=
  takeBit (u.tags=true ∧ (p=.b ∨ p=.c ∨ p=.d))

theorem laws : ∀ u : Operation,∀ p : Lane,u.agrees p →
    let v := u.skipBit p .b
    let l := u.skipBit p .c + u.skipBit p .d
    takeBit (p=.centered) = takeBit (u.finishes=true) ∧
    v ≤ takeBit (p=.b) ∧ l ≤ takeBit (p=.c)+takeBit (p=.d) ∧
    u.linked p ≤ v+l ∧ v+l+takeBit (u.finishes=true) ≤
      u.linked p+takeBit (u.starts=true)+takeBit (u.fresh=true) ∧
    u.linked p ≤ takeBit (u.tags=true) ∧ takeBit (u=.early) ≤ takeBit (u.tags=true) ∧
    takeBit (u.finishes=true) ≤ takeBit (u.starts=true)+takeBit (u.fresh=true) ∧
    (∀ last : Bool,
      let x := u.advances last p
      takeBit (x=.centered) = takeBit (u.starts=true) ∧
      takeBit (x=.a) = takeBit (u.fresh=true)+takeBit (u=.early) ∧
      takeBit (x=.b)+takeBit (u=.early)+(if last then v else 0) =
        takeBit (u.tags=true)+takeBit (p=.a)+(if last then takeBit (p=.b) else 0) ∧
      takeBit (x=.c)+(if last then 0 else v) = (if last then 0 else takeBit (p=.b)) ∧
      takeBit (x=.d)+l = takeBit (p=.c)+takeBit (p=.d)) := by
  intro u p; cases u <;> cases p <;> decide +kernel

#print axioms laws
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

