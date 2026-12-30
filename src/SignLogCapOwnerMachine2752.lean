import SignLogCapOwnerHeap2752
import SignLogCapProjection2752

/-! See docs/reduction/SignLogCapOwnerMachine2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows (Header drawSplit oracleAt payload localFailure)
open Uniform2752.GiveUp.LogRows.Orders (Root CapEvents CapLocal)
open Uniform2752.Asked (projected restrict_eval)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Issue (haltRun)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {D : Finset Query} {s : MachineState} {p : Place}
    {sk : SecretKey} {m : Message} {ref h : Hash} {sa : Salt} {a : BitVec 256}
    {n b c : ℕ} {u : D → Ans} {tape : Fin (2^25) → Ans}

def ownerHash (p : Place) (h : Hash) : Hash := projected (permitted (.leaf p)) h

def ownerState (sk : SecretKey) (m : Message) (sa : Salt) (a : BitVec 256)
    (ref : Hash) (p : Place) (h : Hash) : MachineState :=
  ownerStart (evalWithAnswerFn h (launch sk m)) sa a p ((S sk m sa a).r1 ref p).2.2

theorem owner_miss (bad : localFailure 0 p (S sk m sa a) h ref) :
    issued (haltRun (ownerHash p h) (ownerState sk m sa a ref p h)).1 ≠ true := by
  change (evalWithAnswerFn h (segment sk m (.leaf p)
    (fun v => owner v sa a p ((S sk m sa a).r1 ref p).2.2))).2 = none at bad
  simp only [segment,evalWithAnswerFn_bind,restrict_eval,owner,
    evalWithAnswerFn_pure] at bad
  change (if issued (haltRun (ownerHash p h) (ownerState sk m sa a ref p h)).1
    then some () else none) = none at bad
  intro yes
  rw [if_pos yes] at bad
  contradiction

def OwnerMachine (hdr : Header D 0 p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (tape : Fin (2^25) → Ans) (sk : SecretKey) (m : Message)
    (sa : Salt) (a : BitVec 256) (ref : Hash) : Prop :=
  let Z := (drawSplit hdr.draw).N → Ans
  ∃ (carry : Z → Fin (newCT 0)) (root : Z → Root) (ovf : Z → Prop),
    CapEvents 0 root ovf ∧
    ∀ v : Uniform2752.GiveUp.LogRows.R D 0 p → Ans,
      let z := ((drawSplit hdr.draw).equiv v).1
      let g := oracleAt (i := 0) (p := p) s n u tape v
      let f := ownerHash p g
      (root z).Good 0 → ¬ ovf z →
      LogCap.OwnerPass.Prepared f (carry z) (fun j => f (OfferClass.packet 0 b c (payload j)))
        ((root z).order 0) (ownerState sk m sa a ref p g)

theorem OwnerMachine.local_order {hdr : Header D 0 p b c}
    (machine : OwnerMachine hdr s n u tape sk m sa a ref) :
    CapLocal hdr s n u tape (S sk m sa a) ref := by
  obtain ⟨carry,root,ovf,events,steps⟩ := machine
  refine ⟨carry,root,ovf,events,fun v ok clear bad => ?_⟩
  let g := oracleAt (i := 0) (p := p) s n u tape v
  have eq : (fun j => g (OfferClass.packet 0 b c (payload j))) =
      (fun j => ownerHash p g (OfferClass.packet 0 b c (payload j))) :=
    funext fun j => (packet_projected hdr g (payload j)).symm
  unfold g at eq
  erw [eq]
  obtain ⟨l,I,start,j,d,order,init,pre,zero,size,room⟩ := steps v ok clear
  change (evalWithAnswerFn g (segment sk m (.leaf p)
    (fun w => owner w sa a p ((S sk m sa a).r1 ref p).2.2))).2 = none at bad
  simp only [segment,evalWithAnswerFn_bind,restrict_eval] at bad
  exact order.loss (v := evalWithAnswerFn g (launch sk m)) (p := p) (r := sa) (a := a)
    (target := ((S sk m sa a).r1 ref p).2.2) init pre zero size room bad

#print axioms owner_miss
#print axioms OwnerMachine.local_order
end
end Alias29.U2752.SignerLog.Scan.TargetStages
