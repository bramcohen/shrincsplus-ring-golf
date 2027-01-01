import SignLogCapLowerBalance2752
import SignLogCapLowerHandoff2752
/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Transfer Stop Again)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 1800000

abbrev Invariant := MachineState → Nat → Nat → Prop

structure Pass (s t : MachineState) : Prop where
  transfer : Transfer s t
  pad : t.getMem 0x18f8 = s.getMem 0x18f8

def Until (h : Hash) (p : Place) (l : Layer) (I : Invariant) (s : MachineState) (b o : Nat) :=
  ∃ u c d left rest, FixedSegment SignerLog.image h (fun w => w = u) s c d ∧
    c + left ≤ b ∧ d + rest ≤ o ∧ Pass s u ∧ Stop p l u ∧
    ∀ t, Again h l u t → I t left rest

variable {h : Hash} {p : Place} {l : Layer} {s t u : MachineState} {I : Invariant}
    {b o c d k n q r : Nat} {a z : Account}

theorem Pass.trans (f : Pass s t) (g : Pass t u) : Pass s u :=
  ⟨⟨g.transfer.base.trans f.transfer.base,g.transfer.saved.trans f.transfer.saved,
    g.transfer.count.trans f.transfer.count,f.transfer.frame.trans g.transfer.frame⟩,
    g.pad.trans f.pad⟩

theorem pass_kept (keep : TopSeek.Kept s t) : Pass s t :=
  ⟨⟨keep.regs _ (by decide),congrFun keep.mem _,congrFun keep.mem _,
    fun _ _ => congrFun keep.mem _⟩,congrFun keep.mem _⟩

theorem Until.pre (tail : Until h p l I t k n)
    (run : FixedSegment SignerLog.image h (fun w => w = t) s c d)
    (tr : Pass s t) (cb : c+k ≤ b) (co : d+n ≤ o) : Until h p l I s b o := by
  obtain ⟨u,c',d',left,rest,path,hb,ho,pass,stop,again⟩ := tail
  refine ⟨u,c+c',d+d',left,rest,run.bind ?_,by omega,by omega,tr.trans pass,stop,again⟩
  intro w eq
  subst w
  exact path

theorem Until.pay (tail : Until h p l I t (blocksLeft l z) (remaining l z r))
    (run : FixedSegment SignerLog.image h (fun w => w = t) s c d)
    (tr : Pass s t) (price : Pays l a q z r c d) :
    Until h p l I s (blocksLeft l a) (remaining l a q) :=
  tail.pre run tr price.blocks price.cost

theorem Until.steps (tail : Until h p l I t (blocksLeft l z) (remaining l z r))
    (run : Steps SignerLog.image s d d t) (tr : Pass s t)
    (price : Pays l a q z r 0 d) :
    Until h p l I s (blocksLeft l a) (remaining l a q) :=
  tail.pay (.steps run (.next rfl)) tr price

theorem terminal (run : FixedSegment SignerLog.image h (fun w => w = t) s c d)
    (tr : Pass s t) (stop : Stop p l t) (no : ∀ h v, ¬Again h l t v)
    (cb : c ≤ b) (co : d ≤ o) : Until h p l I s b o :=
  ⟨t,c,d,0,0,run,cb,co,tr,stop,fun v go => (no h v go).elim⟩

#print axioms Until.pre
#print axioms Until.steps
#print axioms terminal
end Alias29.U2752.LogHeap.Meter
