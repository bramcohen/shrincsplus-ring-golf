import R9aPaymentRow2752
import SignLogCapIssueCallback2752

/-! See docs/reduction/R9aPaymentSearch2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer Handoff)
open Attached.Route (Request Report Following SameSalt Ring)
open SignerLog.Scan.Offers (SearchAfter)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open LogCap (HasCounts)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {z tree old d u s t v T : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {l : Layer}
open SignerLog.Refusal (Row)
open SignerLog.Scan (failedStage)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Signer.Scan.Stores.OwnerOffer (Tree query)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Resume)
open SignerLog.History (im)
open LogCap (CallerExit OwnerFrame)
variable {J : MachineState → Prop} {O : Tree → MachineState → Prop}
    {R x y : MachineState} {b : Tree}

/-- One positive seek, possibly followed by a callback before the next seek. -/
def CallbackAt (h : Hash) (b : Tree) (v y : MachineState) : Prop :=
  (∃ n, Prefix SignerLog.image h ownerStop v y n ∧ n ≤ 12265) ∧
    Done b v y (h (query v))

inductive Visits (h : Hash) (J : MachineState → Prop) (O : Tree → MachineState → Prop)
    (R : MachineState) : MachineState → Prop where
  | initial : J R → Visits h J O R R
  | again {x v y : MachineState} {b : Tree} :
      Visits h J O R x → Positive h im x v → O b v →
      CallbackAt h b v y → Resume b v y → J y → Visits h J O R y

theorem CallbackAt.arrived (a : CallbackAt h b v y) : Arrived v h y := by
  obtain ⟨_,pre,_⟩ := a.1
  exact arrived_of_prefix pre

theorem Visits.arrived (a : Visits h J O R x) : Arrived R h x := by
  induction a with
  | initial _ => exact .next rfl
  | again _ pos _ cb _ _ ih => exact join ih (join pos.path cb.arrived)

/-- The last seek either returned directly or reached a callback. -/
def ReturnAt (h : Hash) (J : MachineState → Prop) (O : Tree → MachineState → Prop)
    (R y : MachineState) : Prop :=
  ∃ x, Visits h J O R x ∧ (Positive h im x y ∨
    ∃ v b, Positive h im x v ∧ O b v ∧
      ∃ n, Prefix SignerLog.image h ownerStop v y n ∧ n ≤ 12265)

def Chosen (h : Hash) (J : MachineState → Prop) (O : Tree → MachineState → Prop)
    (R v y : MachineState) (b : Tree) : Prop :=
  (∃ x, Visits h J O R x ∧ Positive h im x v) ∧ O b v ∧
    CallbackAt h b v y ∧ y.getReg .x10 = 1 ∧ y.pc = b.link

theorem ReturnAt.arrived (a : ReturnAt h J O R y) : Arrived R h y := by
  obtain ⟨x,run,pos|⟨v,b,pos,_,_,pre,_⟩⟩ := a
  · exact join run.arrived pos.path
  · exact join run.arrived (join pos.path (arrived_of_prefix pre))

theorem Chosen.arrived (a : Chosen h J O R v y b) : Arrived R h y := by
  obtain ⟨_,run,pos⟩ := a.1
  exact join run.arrived (join pos.path a.2.2.1.arrived)

structure Transitions (z tree : MachineState) (h : Hash) (mark : Mark)
    (fs : History Place) (i j : ℕ) (p : Place) (R T : MachineState)
    (J : MachineState → Prop) (O : Tree → MachineState → Prop) : Prop where
  initial : J R
  seek : ∀ x, Visits h J O R x → J x → Arrived x h T →
    ∃ v, Positive h im x v ∧ (CallerExit z tree h mark fs i j p v ∨ ∃ b, O b v)
  ready : ∀ b v, O b v → LogCap.OwnerPass.Ready b v ∧
    OwnerFrame z tree h mark fs i j p v ∧ ∃ r : Row, failedStage r = .owner ∧ b.link = r.caller
  resume : ∀ b v y, O b v → CallbackAt h b v y → Resume b v y → J y

theorem owner (a : LogCap.ScanAt z tree h mark fs i j old)
    (run : Arrived R h T) (halt : Issued.Halt im T)
    (tr : Transitions z tree h mark fs i j p R T J O) :
    (∃ y, ReturnAt h J O R y ∧ Arrived y h T ∧
      ∃ r : Row, failedStage r = .owner ∧ LogCap.Back z tree h mark fs i j p r y ∧
        y.getReg .x10 = 0) ∨
      ∃ v y b, Chosen h J O R v y b ∧ Arrived y h T := by
  have last : ∀ y, CallerExit z tree h mark fs i j p y → Arrived y h T →
      ∃ r : Row, failedStage r = .owner ∧ LogCap.Back z tree h mark fs i j p r y ∧
        y.getReg .x10 = 0 := by
    rintro y ⟨r,eq,pc,fr,zero|four⟩ tail
    · exact ⟨r,eq,fr.back a eq pc,zero⟩
    · have rej : Issued.Path h SignerLog.image True (fun _ => False) y :=
        LogCap.four_path r pc four
      exact (Arrived.halt_post tail halt rej fun _ f => f.elim).elim
  obtain ⟨N,ticks⟩ := Ticks.of_path run
  have start : Visits h J O R R := .initial tr.initial
  have jx := tr.initial
  suffices ∀ n x, Visits h J O R x → J x → Arrived x h T → Ticks im h T n x →
      (∃ y, ReturnAt h J O R y ∧ Arrived y h T ∧
        ∃ r : Row, failedStage r = .owner ∧ LogCap.Back z tree h mark fs i j p r y ∧
          y.getReg .x10 = 0) ∨
        ∃ v y b, Chosen h J O R v y b ∧ Arrived y h T from this N R start jx run ticks
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x visits j here fuel
    obtain ⟨v,pos,next⟩ := tr.seek x visits j here
    have av := Arrived.peel pos.path here halt
    rcases next with e|⟨b,offer⟩
    · exact .inl ⟨v,⟨x,visits,.inl pos⟩,av,last v e av⟩
    obtain ⟨ready,fr,r,eq,link⟩ := tr.ready b v offer
    obtain ⟨y,k,pre,cap,exit⟩ := LogCap.callback_exits ready fr eq link
    have step : Arrived v h y := arrived_of_prefix pre
    have ay := Arrived.peel step av halt
    rcases exit with e|⟨done,again⟩|⟨done,one,pc⟩
    · exact .inl ⟨y,⟨x,visits,.inr ⟨v,b,pos,offer,k,pre,cap⟩⟩,ay,last y e ay⟩
    · have cb : CallbackAt h b v y := ⟨⟨k,pre,cap⟩,done⟩
      have jy := tr.resume b v y offer cb again
      obtain ⟨m,lt,rv⟩ := pos.lt fuel halt
      obtain ⟨m',le,ry⟩ := rv.peel halt step
      exact ih m' (by omega) y (.again visits pos offer cb again jy) jy ay ry
    · exact .inr ⟨v,y,b,⟨⟨x,visits,pos⟩,offer,⟨⟨k,pre,cap⟩,done⟩,one,pc⟩,ay⟩

#print axioms CallbackAt.arrived
#print axioms Visits.arrived
#print axioms ReturnAt.arrived
#print axioms Chosen.arrived
#print axioms owner
end Alias29.U2752.SignerLog.CapIssue.Payment
