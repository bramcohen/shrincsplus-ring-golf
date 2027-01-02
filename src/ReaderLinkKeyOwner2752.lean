import ReaderLinkKeyChain2752
import ReaderLinkPaymentSplit2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile)
open PathWire.Selected (Offer)
open SignerLog.CapIssue (Arrived arrived_of_prefix)
open SignerLog.CapIssue.Payment (join)
open Issue (Prefix ownerStop haltRun)
open Issue.Opening (log_not_issued)
open LogCap (HasCounts)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {x : Paid} {s t u d w z a b : MachineState} {y : ℕ}
open Uniform2752.SignRows (Stages)
open SignerLog.Refusal (Row)
open SignerLog.Scan (failedStage)
open Payment (RingCut Zero stages result chain)

open Uniform2752.Reader.PM (CutCell Zeros packetRow)
open Uniform2752.Digest (Place)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (recurs throughTrace throughSteps)
variable {p : Place} {zeros : Zeros p} {q : Query}

open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Reuse.Mask (Addr)
variable {A : Addr}
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (QueryFuel noOfferRead)

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout.Exposure
  (noKey)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords)
open Uniform2752.Reader.PaidCylinder (key_none)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2752.Reader.Program (queryList)
open Alias29.U2752.Top (root scanFull)
open Alias29.Images.FieldTree (Node)
open Alias29.Contest (machinePrograms)

theorem owner_no_key {a : Addr} (ok : ownerChecked a q) : noKey q := by
  by_contra key
  obtain ⟨lo,hi⟩ := ok.2 (key_none key)
  have n : (unpackWord q.2 0).toNat ≠ 0x80003200 := by omega
  have m : (unpackWord q.2 0).toNat % 2^33 ≠ 0x80003a00 := by omega
  apply key
  unfold noKey classifyQuery
  split_ifs <;> try exact ⟨by simp,by simp,by simp⟩
  simp only [classifyWords,if_neg n,if_neg m]
  split_ifs <;> simp

theorem keyRing (launch : Launch x d w) (cut : RingCut x d w u)
    (key : ¬ noKey q)
    (pre : Prefix image x.h ownerStop u z 359) (read : recurs image x.h q z) :
    (∃ r t, FailedAt x r t ∧ recurs image x.h q t) ∨
    ∃ v t, ReturnedOffer x v t ∧ recurs image x.h q t := by
  obtain ⟨past,ready,bits,h1⟩ := cut.facts
  obtain ⟨s,a,b,f,rows⟩ := firstSeeksWithRows launch ready
  have eq : z = s := (congrArg Prod.fst (pre 0)).symm.trans (congrArg Prod.fst (f.pre 0))
  subst z
  obtain ⟨t,v,i,j,left,right,alt⟩ := f.receipts launch ready rows
  have rt : recurs image x.h q t := by
    obtain ⟨path,qs,tr,ok⟩ := left
    exact throughTrace path tr (fun mem => key (owner_no_key (ok q mem))) read
  rcases alt with ⟨⟨q,n,m,pre,post,_,sel⟩,_⟩ |
    ⟨k,l,⟨c,eq⟩,other,sp,fr,cf,kept,_,room⟩
  · exact .inr ⟨q,t,⟨d,w,u,s,a,b,launch,cut,f,n,m,pre,post,sel⟩,rt⟩
  · subst k
    obtain ⟨r,ownerRow,pc,zero⟩ := zeroCaller c
    have frame := (LogCap.ring_frame x.scan f.ring f.table).move (frameAtReturn fr cf) sp
    refine .inl ⟨r,t,⟨join past (arrived_of_prefix (f.pre.trans left.1)),
      frame.back x.scan ownerRow pc,zero,(f.topBank.move kept).small,?_⟩,rt⟩
    have miss : ((stages x).r0 x.h x.p).2 = none := modelZero right other room
    change ((stages x).r3 x.h x.p).2.1 = true ∧ ((stages x).r2 x.h x.p).2.1 = true at bits
    change ((stages x).r1 x.h x.p).2.1 = true at h1
    rw [ownerRow,Stages.outcome,if_pos bits.1,if_pos bits.2,if_pos h1,miss]



theorem signer_no_key {sk : SecretKey} {m : Message} {h : Hash} {pair : Node × Node}
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (seen : q ∈ queryList h (machinePrograms SignerLog.sub .sign (sk,m))) :
    noKey q := by
  by_contra key
  have plain : (unpackWord q.2 0).toNat ≠ 3 := by
    intro e
    apply key
    unfold noKey classifyQuery
    rw [e]
    split_ifs <;> exact ⟨by intro h; cases h,by intro h; cases h,by intro h; cases h⟩
  have last := QueryFuel.signer_key_payment top plain key seen
  obtain ⟨x,_,_,_,bank,_,read,no⟩ := last
  obtain ⟨d,w,n,c,steps,_,_,launch⟩ := LogCap.BootProof.physicalLaunchGoal x bank
  rcases Payment.keyChain launch (.steps steps (.next rfl)) key (throughSteps steps read)
      with ⟨l,t,zero,rt⟩|⟨u,z,cut,_,rz,pre⟩
  · obtain ⟨past,back,tag,bad⟩ := zero.facts
    obtain ⟨_,_,_,record,_⟩ := zero
    exact no ⟨_,t,⟨past,back,tag,record.top.small,bad⟩,rt⟩
  · rcases keyRing launch cut key pre rz with fail | ⟨_,_,offer,rt⟩
    · exact no fail
    · exact noOfferRead offer rt


#print axioms owner_no_key
#print axioms keyRing
#print axioms signer_no_key
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
