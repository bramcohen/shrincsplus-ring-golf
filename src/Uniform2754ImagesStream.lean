import Uniform2754ImagesMessage
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Alias29.Shortage (qLow)
open Short2755.Primary.RootGame.Alias29.External.Projection
open Alias29.U2754.Digest (Answer)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book
set_option exponentiation.threshold 600
abbrev Messages := MsgSlot → BitVec 256
def messageIndex : MsgSlot ↪ ↥book := ⟨Subtype.val,Subtype.val_injective⟩
def refill (x : Input book) (z : Messages) : Input book :=
  (Fair.fill messageIndex z x.1,x.2)
def prior (c : Context) : Context := fun q => if qLow q.val = 3 then 0 else c q

theorem refill_law : Fair (fun y : Input book × Messages => refill y.1 y.2) := by
  let swap : Input book × Messages ≃ (Messages × Context) × Wire.Table :=
    (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm
  exact (Fair.equiv swap).comp ((Fair.extend (V:=BitVec 256) messageIndex).prod
    (g:=@id Wire.Table) (fun _ => rfl))

theorem prior_eq (x : Input book) (z : Messages) :
    prior (context (refill x z)) = prior (context x) := by
  funext q
  by_cases h : qLow q.val = 3
  · simp [prior,h]
  have no : ¬∃ j,messageIndex j = q := by
    rintro ⟨j,rfl⟩
    exact h j.property
  simp [prior,context,refill,Fair.fill,Fair.pick,no]

variable (sk : SecretKey) (m : Message) (n : ℕ) (hn : n ≤ 2^64)
def offset (c : Context) := Short2755.Primary.RootGame.Alias29.External.Projection.start
  (prior c (saltSlot sk m))
def answers (c : Context) : Fin n → Answer :=
  fun i => (c (series m (offset sk m c) n hn i).val).toFin

theorem answers_refill (x : Input book) :
    Fair (fun z => answers sk m n hn (context (refill x z))) := by
  let ix := series m (offset sk m (context x)) n hn
  have e : (fun z => answers sk m n hn (context (refill x z))) =
      fun z : Messages => fun i => (z (ix i)).toFin := by
    funext z i
    unfold answers offset
    rw [prior_eq]
    have ok := visible (q:=(ix i).val.val) (Or.inl (ix i).property)
    change (if publicInput (ix i).val.val then (refill x z).1 (ix i).val else 0).toFin = _
    rw [if_pos ok]
    exact congrArg BitVec.toFin (Fair.fill_at messageIndex z x.1 (ix i))
  rw [e]
  exact (Fair.restrict (V:=BitVec 256) ix).comp
    (Fair.equiv (Equiv.piCongrRight (fun _ : Fin n => (BitVec.equivFin.toEquiv : BitVec 256 ≃ Answer))))
#print axioms answers_refill
end
end Alias29.U2754.Images.Bank
