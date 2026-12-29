import SignLogCapStable2752
import SignLogCapLowerSweep2752
import SignLogCapOwnerSweep2752

/-! See docs/reduction/SignLogCapResumed2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again parent)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {z : Site} {s t u : MachineState} {ps : List Word} {d : Word} {p : Place}
    {x y : RowLabel} {xs : List RowLabel} {b : Bool} {h : Hash}

structure AtScan (z : Site) (s : MachineState) (b : Bool) (y : RowLabel)
    (ps : List Word) (d : Word) (xs : List RowLabel) : Prop where
  index : s.getReg .x13 = TopSeek.field s 24
  row : RootRow s b y
  zone : Zone z s
  loaded : Loaded z s b y ps d xs
  bounds : ∀ q ∈ ps, (Scan.cur s).toNat < q.toNat ∧ q.toNat + 32 ≤ 2^32

theorem Live.scan (a : Live z s b y ps d xs) (zone : Zone z s) (h : Hash) :
    ∃ t, SignerLog.Scan.TargetStages.Issue.Prefix SignerLog.image h z.cut s t 19 ∧
      Reload s t ∧ AtScan z t b y ps d xs := by
  obtain ⟨v,path,get,load⟩ := a.load h
  refine ⟨v,path,get,get.index.trans get.same.bit.symm,a.row.move get.same,zone.move get.same,load,?_⟩
  rw [show Scan.cur v = Scan.cur s from congrArg (· + 28) get.node]
  exact a.bounds

theorem AtScan.resume (a : AtScan z s b y ps d (x::xs)) (go : Routed z s u b y x ps d xs)
    (back : Back z u t) (rest : ∃ q qs, ps = q::qs ∧ Scan.saved t = q+28 ∧
      Scan.selected t = q+28 ∧ Contents t (Scan.selected t) qs d xs) :
    Zone z t ∧ Live z t b y ps.tail d xs := by
  have move := go.same back a.row a.zone
  obtain ⟨q,qs,rfl,saved,_,tail⟩ := rest
  refine ⟨a.zone.move move,back.pc,a.row.move move,?_,tail,?_⟩
  · rw [saved]
    exact a.loaded.layout.nz q (List.mem_cons_self ..)
  · rw [show Scan.cur t = Scan.cur s from congrArg (· + 28) move.node]
    exact fun w hw => a.bounds _ (List.mem_cons_of_mem _ hw)

theorem owner_back {l : OwnerOffer.Tree} {reply : BitVec 256}
    (zero : u.getReg .x7 = 0) (done : OwnerOffer.Callback.Done l u t reply)
    (resume : OwnerOffer.Callback.Resume l u t) : Back (.owner l) u t := by
  refine ⟨?_,congrArg OwnerOffer.Snapshot.node done.snapshot,
    congrArg OwnerOffer.Snapshot.root done.snapshot,congrArg OwnerOffer.Snapshot.pass done.snapshot,
    congrArg OwnerOffer.Snapshot.twins done.snapshot,?_⟩
  · rw [resume.pc,if_pos (show (OwnerOffer.regs u).pass = 0 from zero)]
    cases l <;> rfl
  · intro w hw
    change 0x100070 ≤ w.toNat at hw
    apply done.frame
    · unfold OwnerOffer.Callback.Away OwnerOffer.Outside
      refine ⟨by omega,by omega,by omega,?_⟩
      rintro rfl
      exact absurd hw (by decide)
    · rintro rfl
      exact absurd hw (by decide)

theorem lower_back {l : Layer} (zero : u.getReg .x7 = 0) (resume : Again h l u t) :
    Back (.lower l) u t := by
  refine ⟨?_,congrArg UpperOffer.Snapshot.node resume.done.snapshot,
    congrArg UpperOffer.Snapshot.root resume.done.snapshot,congrArg UpperOffer.Snapshot.pass resume.done.snapshot,
    congrArg UpperOffer.Snapshot.twins resume.done.snapshot,?_⟩
  · rw [resume.next.pc,if_pos (show (UpperOffer.regs u).pass = 0 from zero)]
    cases l <;> rfl
  · intro w hw
    change 0x92000 ≤ w.toNat ∧ (w.toNat < 0xb2010 ∨ 0xb2070 ≤ w.toNat) at hw
    apply resume.done.frame
    · unfold UpperOffer.Callback.Away UpperOffer.Outside UpperOffer.Callback.Unchanged
      refine ⟨by omega,by omega,by omega,?_⟩
      rintro rfl
      exact absurd hw (by decide)
    · rintro rfl
      exact absurd hw (by decide)

theorem AtScan.owner {l : OwnerOffer.Tree} {c : Fin (newCT 0)} {reply : BitVec 256}
    (a : AtScan (.owner l) s b y ps d (x::xs)) (f : OwnerFrame l p c s ps)
    (go : Routed (.owner l) s u b y x ps d xs) (done : OwnerOffer.Callback.Done l u t reply)
    (resume : OwnerOffer.Callback.Resume l u t) :
    Zone (.owner l) t ∧ Live (.owner l) t b y ps.tail d xs :=
  a.resume go (owner_back ((go.regs .x7 (by decide)).trans a.row.lazy) done resume)
    (go.after_owner f done)

theorem AtScan.lower {l : Layer} {c : Fin (newCT (parent l).idx)}
    (a : AtScan (.lower l) s b y ps d (x::xs)) (f : LowerFrame l p c s ps)
    (go : Routed (.lower l) s u b y x ps d xs) (resume : Again h l u t) :
    Zone (.lower l) t ∧ Live (.lower l) t b y ps.tail d xs :=
  a.resume go (lower_back ((go.regs .x7 (by decide)).trans a.row.lazy) resume)
    (go.after_lower f resume)

end Alias29.U2752.LogHeads.Bucket.Site
