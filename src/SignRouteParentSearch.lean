import SignRouteFirstParent
import SignRouteTipAtPair

/-! Statement and proofs; built by the lead before landing.

The lower search that starts at the first matched pair can run the insertion into the empty list of
the parent first. The insertion costs one block. Its destination is the list slot of the parent, and it keeps the
offer counter, the caller link and the safe words, which is stated as a transfer.
Every resume state of the search after the insertion is still a resume state of the search. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (addr cut lists seekPC)
open TopSeek (word first field loc)
open RingRows (Run)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y x m : MachineState} {h : Hash}
  {L : MachineState → Prop} {I : MachineState → Nat → Prop} {price : Nat} {p : Place}

/-- The destination of the insertion into the parent is the list slot of the parent. -/
theorem PairEntry.parent_dest (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    TopHash.slot m = lists l (cut l / 2) := by
  have empty : EmptyFrame l (cut l / 2) m := by
    apply emptyFrame d.init (by cases l <;> decide) (by cases l <;> decide)
      a.ordered.frame (by cases l <;> rfl)
    rintro q hq
    have sep : q.toNat < 0xc0000 ∧ q ≠ siblingPtr l ∧ q ≠ parentPtr l + 24 ∧
        q ≠ addr (cut l) ∧ 0x92000 ≤ q.toNat := by
      rcases hq with rfl|rfl|rfl <;> cases l <;> decide
    obtain ⟨hi,ne,par,node,lo⟩ := sep
    exact (a.mem q par ne (.inl (lt_of_lt_of_le hi (right_span l).1))).trans
      (d.heap q lo hi node par)
  exact empty.dest

/-- The insertion into the empty parent list keeps the counter and the link of the caller. -/
theorem PairEntry.insert_transfer (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y)
    {w : MachineState} {c : BitVec 256}
    (ins : OwnerMatched.Inserted (seekPC l) (matched l) m w c 0 (parentMod l)) :
    Transfer m w := by
  have dest := a.parent_dest d
  have span := LowerFrames.list_span (l := l) (j := cut l / 2) (by cases l <;> decide)
  have keep (q : Word) (safe : q.toNat < 0x2000 ∨ (0x2060 ≤ q.toNat ∧ q.toNat < 0x92000) ∨
      (0xb2000 ≤ q.toNat ∧ q.toNat < 0xc0000) ∨ 0xff6000 ≤ q.toNat) : w.getMem q = m.getMem q := by
    refine ins.mem q (by omega) ?_ ?_ (fun j hj => absurd hj (by omega))
    · rw [a.ordered.frame]
      rintro rfl
      cases l <;> exact absurd safe (by decide)
    · rw [dest]
      rcases safe with h|h|h|h
      · left; omega
      · left; omega
      · left; omega
      · right; omega
  exact ⟨(ins.regs _ (by decide)),keep _ (by decide),
    keep _ (by decide),by
      intro q safe
      unfold Safe at safe
      exact keep _ (by omega)⟩

/-- After the insertion the search is at the resume state of the parent record. -/
def AfterParent (h : Hash) (l : Layer) (r : MachineState) (L : MachineState → Prop)
    (price : Nat) (I : MachineState → Nat → Prop) (w : MachineState) (k : Nat) : Prop :=
  (k = price ∧ ∃ u s t z v y x m c, L u ∧ TwoTips h l r u s t z v y ∧ PairEntry h l u y x m ∧
    OwnerLoop.Run h m w 1 64 ∧
    OwnerMatched.Inserted (seekPC l) (matched l) m w c 0 (parentMod l)) ∨ I w k

theorem include_parent
    (later : Search h p l (AfterParent h l r L price I)) :
    Search h p l (AtPair h l r L (1 + price) (AfterParent h l r L price I)) := by
  intro y' budget entry env
  rcases entry with ⟨rfl,u,s,t,z,v,y,x,hL,d,pair⟩|resume
  · obtain ⟨w,run,ins⟩ := pair.insert d
    have ring : Run h y' w 1 :=
      run.replay (R := Run h) Run.steps Run.hash Run.trans
    have f := pair.insert_transfer d ins
    have both : AfterParent h l r L price I w price :=
      .inl ⟨rfl,u,s,t,z,v,y,x,y',_,hL,d,pair,run,ins⟩
    obtain ⟨e,k,left,path,lim,g,stop,more⟩ := later w price both (f.env env)
    exact ⟨e,1+k,left,Run.trans ring path,by omega,
      ⟨g.base.trans f.base,g.saved.trans f.saved,g.count.trans f.count,f.frame.trans g.frame⟩,
      stop,fun q again => .inr (more q again)⟩
  · obtain ⟨e,k,left,path,lim,g,stop,more⟩ := later y' budget resume env
    exact ⟨e,k,left,path,by omega,g,stop,fun q again => .inr (more q again)⟩

#print axioms PairEntry.parent_dest
#print axioms PairEntry.insert_transfer
#print axioms include_parent
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
