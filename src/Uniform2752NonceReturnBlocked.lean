import Uniform2752NonceReturnPack

/-! Prior picks are blocked by payments at their physical stage address. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
open RiscvZkvm.Rv64
open _root_.Alias29.U2752
open _root_.Alias29.U2752.LogCap (tailEntry answer saltAt)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived dispatch_banked)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_offer from_result live_cut)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ScanB paidSplit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.Images.FieldTree (Node)
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some)
open _root_.Alias29.Contest
attribute [local irreducible] _root_.Alias29.Contest.SaltWire.index
variable {m : Message} {tree T : MachineState} {pair : Node × Node}


open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ReturnedOffer)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal outerMiss topAgreement)


open Uniform2752.PhysSelect (addrEq excluded)
open Uniform2752.Digest (pick)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (FailedAt)
open _root_.Alias29.U2752.SignerLog.Scan (failedStage)
namespace BankHistory

def Blocked (m : Message) (b : Node × Node) (v : P) :=
  ∃ (x : Paid) r t, x.sk = w.sk ∧ x.h = w.h ∧ x.m = m ∧ x.roots = b ∧
    Arrived x.entry x.h x.t ∧ FailedAt x r t ∧
    evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inl (failedStage r) ∧
    addrEq (failedStage r) v x.p

def picked (m : Message) (b : Node × Node) (i : ℕ) :=
  pick (mark b) (answer (tailEntry w.sk m) w.h i)

def Earlier (m : Message) (b : Node × Node) (i : ℕ) :=
  ∀ k < i, ∀ v, picked w m b k = some v → Blocked w m b v

structure Past (m : Message) (b : Node × Node) (i : ℕ) (fs : Uniform2752.Loop.History P) : Prop where
  old : ∀ v, excluded fs v → Blocked w m b v
  past : Earlier w m b i

variable {w} {i : ℕ} {fs : Uniform2752.Loop.History P} {p : P}

theorem start : Past w m pair 0 [] :=
  ⟨by rintro v ⟨e,mem,_⟩; cases mem,fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Past.skip (a : Past w m pair i fs)
    (miss : selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = none) :
    Past w m pair (i+1) fs := by
  refine ⟨a.old,?_⟩
  intro k hk v hit
  by_cases eq : k = i
  · subst k
    apply a.old
    by_contra off
    unfold picked at hit
    simp [selectPhys,hit,off] at miss
  exact a.past k (by omega) v hit

theorem Past.fail (a : Past w m pair i fs)
    (sel : selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = some p)
    (f : Uniform2754.Calls.Digest.Stage)
    (block : ∀ v, addrEq f v p → Blocked w m pair v) :
    Past w m pair (i+1) ((p,f)::fs) := by
  constructor
  · rintro v ⟨e,mem,eq⟩
    rcases List.mem_cons.mp mem with rfl | old
    · exact block v eq
    exact a.old v ⟨e,old,eq⟩
  intro k hk v hit
  by_cases eq : k = i
  · subst k
    have vp := Option.some.inj (hit.symm.trans (selectPhys_some sel).1)
    subst v
    exact block p (by cases f <;> rfl)
  exact a.past k (by omega) v hit

#print axioms start
#print axioms Past.skip
#print axioms Past.fail
end BankHistory
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
