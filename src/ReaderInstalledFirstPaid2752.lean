import R9aPaymentBoot2752
import SignLogA5Actual2752
import R9aRepair2752
import Top2752LostBound
import InstructionCyclesPositive

/-! See ReaderInstalledProducer2752 §47. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Signer.TopTokens (mark)
open LogCap (tailEntry answer)
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Signer.Scan (atHash reply)
open SignerLog.History (im)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.CapIssue (Arrived)
open Uniform2752.Digest (Mark Place pick)
open Uniform2752.GiveUp.Phys (selectPhys)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {sk : SecretKey} {m : Message} {h : Hash} {pair : Node × Node}
    {a : BitVec 256} {p : Place}

def firstHash (sk : SecretKey) (m : Message) (h : Hash) (a : BitVec 256) :=
  SaltWire.reveal (tailEntry sk m) h 0 a

theorem firstHash_off {q : Query} (away : unpackWord q.2 0 ≠ 3) :
    firstHash sk m h a q = h q := by
  apply SaltWire.reveal_other
  intro eq
  apply away
  rw [eq,SaltWire.index,SaltWire.stream_eq]
  exact BitVec.eq_of_toNat_eq (message_tag _ _)

theorem firstHash_answer :
    answer (tailEntry sk m) (firstHash sk m h a) 0 = a := by
  let s := tailEntry sk m
  have same : firstHash sk m h a (SaltWire.seed s) = h (SaltWire.seed s) := by
    apply SaltWire.reveal_other
    rw [SaltWire.index,SaltWire.stream_eq]
    exact (SaltWire.seed_ne s _).symm
  change firstHash sk m h a (SaltWire.index s (firstHash sk m h a) 0) = a
  rw [SaltWire.index,same]
  exact SaltWire.reveal_here s h 0 a

theorem firstHash_top (m : Message) (a : BitVec 256)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair) :
    evalWithAnswerFn (firstHash sk m h a) (root scanFull sk) = some pair :=
  (LostBound.eval_eq_of_qall common _ (root_common sk)
    (fun _ ok => firstHash_off ok.1)).trans top

theorem firstPaidArrived_with_dispatch (m : Message)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (hit : pick (mark pair) a = some p) :
    ∃ x : Paid, x.sk = sk ∧ x.m = m ∧ x.h = firstHash sk m h a ∧
      x.roots = pair ∧ x.i = 0 ∧ x.j = 0 ∧ x.fs = [] ∧
      x.p = p ∧ x.a = a ∧ TopBank x.old ∧ Arrived x.entry x.h x.t ∧
      x.old = x.v ∧ ∃ n c, Steps im (reply x.old x.a) n c x.t ∧ c ≤ 413 := by
  let g := firstHash sk m h a
  have same := firstHash_top m a top
  obtain ⟨tree,boot⟩ := (LogCap.BootProof.topAgreement sk m g pair same).returned
  obtain ⟨past,scan,start,front⟩ := boot.arrivedBank same
  have sel : selectPhys (mark pair) [] (answer (tailEntry sk m) g 0) = some p := by
    rw [show answer (tailEntry sk m) g 0 = a from firstHash_answer,selectPhys,hit]
    simp [Option.filter,Uniform2752.PhysSelect.excluded]
  obtain ⟨n,c,t,run,room,route⟩ := SignerLog.CapIssue.dispatch_banked scan
  rcases route with ⟨miss,_⟩ | ⟨q,chosen,pay⟩
  · exact absurd (sel.symm.trans miss) (by simp)
  · have eq : p = q := Option.some.inj (sel.symm.trans chosen)
    subst q
    exact ⟨⟨sk,m,g,pair,tree,[],0,0,_,t,p,same,boot,front,start,scan.1,sel,pay⟩,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,firstHash_answer,scan.2,past.scan scan.1 run,rfl,n,c,run,room⟩

theorem firstPaidArrived (m : Message)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (hit : pick (mark pair) a = some p) :
    ∃ x : Paid, x.sk = sk ∧ x.m = m ∧ x.h = firstHash sk m h a ∧
      x.roots = pair ∧ x.i = 0 ∧ x.j = 0 ∧ x.fs = [] ∧
      x.p = p ∧ x.a = a ∧ TopBank x.old ∧ Arrived x.entry x.h x.t := by
  obtain ⟨x,key,msg,hash,roots,i,j,fs,place,digest,bank,arrived,_⟩ :=
    firstPaidArrived_with_dispatch m top hit
  exact ⟨x,key,msg,hash,roots,i,j,fs,place,digest,bank,arrived⟩

theorem scan_steps_le_cycles {image : Image} {s t : MachineState} {n c : ℕ}
    (path : Steps image s n c t) : n ≤ c := by
  induction path with
  | refl => exact Nat.le_refl _
  | @step s t u i k c op next rest ih =>
    have positive := instructionCycles_pos i
    omega

private theorem prefix_of_steps {image : Image} (h : Hash) {s t : MachineState} {n c : ℕ}
    (path : Steps image s n c t) : Prefix image h (fun _ => False) s t n := by
  induction path with
  | refl => exact Prefix.refl
  | @step s t u i k c op next rest ih =>
    have head : Prefix image h (fun _ => False) s t 1 :=
      Prefix.ordinary (fun bad => bad) op next
    simpa only [Nat.add_comm 1 k] using head.trans ih

private theorem prefix_of_scan_dispatch {entry tree s t : MachineState} {g : Hash}
    {tag : Mark} {fs : Uniform2752.Loop.History Place} {i j n c : ℕ}
    (scan : LogCap.ScanAt entry tree g tag fs i j s)
    (run : Steps im (reply s (answer entry g i)) n c t) :
    Prefix im g (fun _ => False) s t (12+(1+n)) := by
  have call := LogCap.call scan
  have hash : Prefix im g (fun _ => False) (atHash s) (reply s (answer entry g i)) 1 := by
    unfold reply answer
    rw [← call.atHash.input]
    exact Prefix.hash (fun bad => bad) call.atHash.op call.atHash.mode call.atHash.valid
  exact (prefix_of_steps g call.prep).trans (hash.trans (prefix_of_steps g run))

theorem bankedScan_after_misses {entry tree start : MachineState} {g : Hash} {tag : Mark}
    (initial : ScanB entry tree g tag [] 0 0 start) (past : Arrived entry g start)
    (i : ℕ) (room : i < 2^25)
    (miss : ∀ k < i, pick tag (answer entry g k) = none) :
    ∃ s n, ScanB entry tree g tag [] i 0 s ∧ Arrived entry g s ∧
      Prefix im g (fun _ => False) start s n ∧ n ≤ 426*i := by
  induction i with
  | zero => exact ⟨start,0,initial,past,Prefix.refl,by omega⟩
  | succ k ih =>
    obtain ⟨s,n,scan,arrive,pre,bound⟩ :=
      ih (by omega) (fun j hj => miss j (by omega))
    have skipped := miss k (by omega)
    have selection : selectPhys tag [] (answer entry g k) = none := by
      simp [selectPhys,skipped]
    obtain ⟨r,c,t,run,limit,route⟩ := SignerLog.CapIssue.dispatch_banked scan
    rcases route with ⟨_,cut⟩ | ⟨p,selected,_⟩
    · have live : SignLogCapPotential.Active (k+1) 0 := ⟨by decide,room⟩
      have next : ScanB entry tree g tag [] (k+1) 0 t :=
        Or.resolve_right cut (fun closed => closed.1 live)
      have spent := scan_steps_le_cycles run
      exact ⟨t,n+(12+(1+r)),next,arrive.scan scan.1 run,
        pre.trans (prefix_of_scan_dispatch scan.1 run),by omega⟩
    · exact absurd (selection.symm.trans selected) (by simp)

theorem paidArrived_after_misses (m : Message) (i : ℕ) (room : i < 2^25)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (miss : ∀ k < i, pick (mark pair) (answer (tailEntry sk m) h k) = none)
    (hit : pick (mark pair) (answer (tailEntry sk m) h i) = some p) :
    ∃ x : Paid, x.sk = sk ∧ x.m = m ∧ x.h = h ∧ x.roots = pair ∧
      x.i = i ∧ x.j = 0 ∧ x.fs = [] ∧ x.p = p ∧ TopBank x.old ∧ Arrived x.entry x.h x.t ∧
      ∃ n ≤ 426*(i+1), Prefix im h (fun _ => False) x.v x.t n := by
  obtain ⟨tree,boot⟩ := (LogCap.BootProof.topAgreement sk m h pair top).returned
  obtain ⟨past,initial,started,front⟩ := boot.arrivedBank top
  obtain ⟨s,n,scan,arrive,pre,bound⟩ := bankedScan_after_misses initial past i room miss
  have selection : selectPhys (mark pair) [] (answer (tailEntry sk m) h i) = some p := by
    simp [selectPhys,hit,Option.filter,Uniform2752.PhysSelect.excluded]
  obtain ⟨r,c,t,run,limit,route⟩ := SignerLog.CapIssue.dispatch_banked scan
  rcases route with ⟨skipped,_⟩ | ⟨q,chosen,pay⟩
  · exact absurd (selection.symm.trans skipped) (by simp)
  · have eq : p = q := Option.some.inj (selection.symm.trans chosen)
    subst q
    let x : Paid := ⟨sk,m,h,pair,tree,[],i,0,s,t,p,top,boot,front,started,scan.1,selection,pay⟩
    have spent := scan_steps_le_cycles run
    exact ⟨x,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,scan.2,arrive.scan scan.1 run,
      n+(12+(1+r)),by omega,pre.trans (prefix_of_scan_dispatch scan.1 run)⟩

theorem Paid.frontSteps_le (x : Paid) : LogCap.frontSteps x.sk x.m x.h ≤ 4416150000 := by
  obtain ⟨frame,room,_,_⟩ := x.returned.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  obtain ⟨state,ticks⟩ := LogCap.boot_before_scan frame.pc (by omega)
  obtain ⟨_,front,_⟩ := LogCap.startup_first frame.pc limit
    (by rw [state]; exact frame.state)
    (by rw [state]; exact frame.counter)
    (by rw [state]; exact frame.paid)
  rw [front,ticks]
  exact room

theorem firstPaid (m : Message)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (hit : pick (mark pair) a = some p) :
    ∃ x : Paid, x.sk = sk ∧ x.m = m ∧ x.h = firstHash sk m h a ∧
      x.roots = pair ∧ x.i = 0 ∧ x.j = 0 ∧ x.fs = [] ∧
      x.p = p ∧ x.a = a ∧ TopBank x.old := by
  obtain ⟨x,key,msg,hash,roots,i,j,fs,place,digest,bank,_⟩ := firstPaidArrived m top hit
  exact ⟨x,key,msg,hash,roots,i,j,fs,place,digest,bank⟩

theorem firstPaidAt (m : Message) (p : Place)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair) :
    ∃ x : Paid, x.sk = sk ∧ x.m = m ∧ x.h = firstHash sk m h x.a ∧
      x.roots = pair ∧ x.i = 0 ∧ x.j = 0 ∧ x.fs = [] ∧ x.p = p ∧ TopBank x.old := by
  obtain ⟨a,hit⟩ := SignerLog.Reader.Replay.picked_at (mark pair) p
  obtain ⟨x,k,msg,hash,roots,i,j,fs,place,digest,bank⟩ := firstPaid m top hit
  exact ⟨x,k,msg,by rw [digest]; exact hash,roots,i,j,fs,place,bank⟩

#print axioms firstHash_off
#print axioms firstHash_answer
#print axioms firstHash_top
#print axioms firstPaidArrived_with_dispatch
#print axioms firstPaidArrived
#print axioms bankedScan_after_misses
#print axioms paidArrived_after_misses
#print axioms Paid.frontSteps_le
#print axioms firstPaid
#print axioms firstPaidAt
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
