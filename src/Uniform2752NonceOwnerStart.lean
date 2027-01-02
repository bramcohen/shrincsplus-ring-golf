import Uniform2752NonceOwnerRanks
import ReaderJointReset2752

/-! See ReaderOwnerStart2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.U2754.Images
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
variable [MemberTab (Member F T a D R) D]


open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Physical (Slot)
open Count (Snapshot)

open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept LocalSeek localStart)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
  (focusedEntry focusedEntry_local focusedEntry_spec)
open _root_.Uniform2752.CountScreen (newCT)
open ReturnChoice.Source (Receipt paidReceipt)

variable (input : ShrincsGolf.Input legacy2752.sizes .sign)

def ownerStartAt (p : P) (k : Fin (2^64)) : MachineState :=
  (localStart p k.val k.isLt input).choose

theorem ownerStartAt_spec (p : P) (k : Fin (2^64)) :
    LocalSeek p k.val (ownerStartAt input p k) ∧
    _root_.Alias29.U2752.Signer.Scan.Stores.Menu.High (initialState legacy2752 .sign input) (ownerStartAt input p k) ∧
    (ownerStartAt input p k).getMem 5120 = 0 :=
  (localStart p k.val k.isLt input).choose_spec

/-- Use the focused start whenever the ordered carry is in the paid range. -/
def jointOwnerStartAt (p : P) (k : Fin (2^64)) : MachineState :=
  if bound : k.val < newCT 0 then focusedEntry input p ⟨k.val, bound⟩
  else ownerStartAt input p k

theorem jointOwnerStartAt_of_lt (p : P) (k : Fin (2^64)) (bound : k.val < newCT 0) :
    jointOwnerStartAt input p k = focusedEntry input p ⟨k.val, bound⟩ := by
  rw [jointOwnerStartAt, dif_pos bound]

theorem jointOwnerStartAt_spec (p : P) (k : Fin (2^64)) :
    LocalSeek p k.val (jointOwnerStartAt input p k) ∧
    _root_.Alias29.U2752.Signer.Scan.Stores.Menu.High (initialState legacy2752 .sign input) (jointOwnerStartAt input p k) := by
  by_cases bound : k.val < newCT 0
  · rw [jointOwnerStartAt_of_lt input p k bound]
    obtain ⟨_, _, _, _, _, _, _, high, _, _⟩ :=
      focusedEntry_spec input p ⟨k.val, bound⟩
    exact ⟨focusedEntry_local input p ⟨k.val, bound⟩, high⟩
  · rw [jointOwnerStartAt, dif_neg bound]
    obtain ⟨localSeek, high, _⟩ := ownerStartAt_spec input p k
    exact ⟨localSeek, high⟩

def OwnerInputs.withCarry {M : Type} (f : OwnerInputs M) (k : M → P → Fin (2^64)) :
    OwnerInputs M :=
  {f with start := fun t p => jointOwnerStartAt input p (k t p)}

variable (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (k : Member F T a D R → P → Fin (2^64))
    (hb : Bank.book ⊆ D) (Q : ℕ) (t : Member F T a D R)

def ReachedCarry : Prop :=
  let s := issuedSource (orderedData d (f.withCarry input k)) hb Q t
  ∀ (w : Trial Empty) m z, s.Reached D w m z →
    ∀ q, q = issuedKey w m z → ∀ l : Receipt, l.At s w m q z →
    l.Calls → PaidKept l.x → s.menu.active l.x.p →
      (k t l.x.p).val = (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.result l.x .ht0).2.2

theorem reachedStart_iff :
    ReachedStart d (f.withCarry input k) hb Q t ↔ ReachedCarry input d f k hb Q t := by
  constructor
  · intro a
    dsimp only [ReachedCarry]
    intro w m z reach q key l al calls kept active
    obtain ⟨start,_⟩ := a w m z reach q key l al calls kept active
    exact (jointOwnerStartAt_spec input l.x.p (k t l.x.p)).1.target.symm.trans start.target
  · intro a
    dsimp only [ReachedStart]
    intro w m z reach q key l al calls kept active
    have eq := a w m z reach q key l al calls kept active
    obtain ⟨seek,high⟩ := jointOwnerStartAt_spec input l.x.p (k t l.x.p)
    rw [← eq]
    exact ⟨seek,input,high⟩

#print axioms ownerStartAt_spec
#print axioms jointOwnerStartAt
#print axioms jointOwnerStartAt_of_lt
#print axioms jointOwnerStartAt_spec
#print axioms reachedStart_iff
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
