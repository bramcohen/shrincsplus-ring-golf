import HT3LeafSimWalk
import HT3KeygenSimStep
import TopCall2752

/-! Keygen leaves before the first scan tip. The PRF,
conversion, leaf bodies, frames and all 412
iterations are proved on the branches of Top.leaves itself. -/
namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Alias29.Images.Tree (seed128)
open LeafMark LeafAll Signer.HT3Coeff
open Signer.HT3Marks (Triple)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {sk : SecretKey} {s t u : MachineState} {i g j X : Nat} {co : List Nat}

def total : ExecCost := ⟨29215287,87035316,380723,380723⟩

/-- Include the seven prologue instructions exactly once. -/
theorem prices : (ExecCost.mk 7 7 0 0).add (charges 412 0) = total := by
  decide +kernel

/-- Run the whole group and leaf schedule, returning through x1.
The postcondition keeps the entire exported prefix and the stack. -/
theorem leaves (pc : s.pc = prologue .keygen) (index : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed128 sk) :
    SimRun Image2752.image s (Top.leaves sk) 29215287
      (fun t ls c => Walked s t 0 ls ∧ c = total) := by
  obtain ⟨u,setup,ready,regs,mem⟩ := TreeLeaf.start (prf_at .keygen) pc index
  have start : Cursor sk u 0 [] := by
    refine ⟨TreeLeaf.Seed.of_words ?_,fun _ _ => ready,?_,?_⟩
    · rw [mem _ (by decide),mem _ (by decide),key]
    · intro _ ne
      exact (ne rfl).elim
    · intro h
      omega
  have fuel : 7 + (charges 412 0).steps = 29215287 := congrArg ExecCost.steps prices
  have path := walk leafStep 412 start rfl
  refine (SimRun.steps_then setup path).conseq fuel.le ?_
  rintro t ls _ ⟨_,⟨a,rfl⟩,_,rfl⟩ -
  refine ⟨⟨⟨a.kept.link.trans (regs _ (by decide)),a.kept.stack.trans (regs _ (by decide)),
    ?_⟩,a.final,a.length,a.triples⟩,prices⟩
  intro p hp bound
  refine (a.kept.frame p hp bound).trans (mem p ?_)
  intro eq
  exact hp.2.2 (congrArg BitVec.toNat eq)

private theorem saved {ls : List Top.Leaf} (a : Walked s t 0 ls) :
    t.getMem 0xb2000 = s.getMem 0xb2000 ∧ t.getMem 0xb2008 = s.getMem 0xb2008 := by
  constructor <;> apply a.kept.frame
  all_goals
    first | decide | (unfold Safe LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers OutsideLoop Outside; decide)

/-- The split required by the scan setup. The count ends at the return
to 0x1158, before port setup, frame initialization or the first tip. -/
theorem keygen {a : MachineState}
    (inv : Invocation Image2752.image 300 sk a u) (out : TopCall.Leaves 0x1148 u s) :
    SimRun Image2752.image s (Top.leaves sk) 29215287 (fun t ls c =>
      c.blocks = 380723 ∧ c.cycles = 87035316 ∧ t.pc = 0x1158 ∧
      t.getMem 0xb2000 = 0x1020 ∧ t.getMem 0xb2008 = 0 ∧
      ∀ i, i < 412 → Triple t i ((Top.triples ls).getD i default)) := by
  have zero := (out.regs .x11 (by decide)).trans inv.index
  refine (leaves (sk := sk) out.pc zero (out.seed inv.key)).conseq le_rfl ?_
  rintro t ls _ ⟨r,rfl⟩ -
  obtain ⟨link,tree⟩ := saved r
  refine ⟨rfl,rfl,?_,link.trans (out.saved.trans inv.ret),
    tree.trans (out.index.trans inv.index),?_⟩
  · rw [r.final.pc,r.kept.link,out.ra]
    rfl
  · intro i hi
    have pair := r.triples i (by have := r.length; omega) default
    rw [Nat.zero_add] at pair
    exact pair

/-- The same split directly from the keygen loader. The twelve
entry instructions precede the leaf phase, with no extra HASH calls. -/
theorem initial (sg vf : Image) (sk : SecretKey) :
    SimRun Image2752.image (initialState (submission Image2752.image sg vf) .keygen sk)
      (Top.leaves sk) 29215299 (fun t ls c =>
        c.blocks = 380723 ∧ c.cycles = 87035328 ∧ t.pc = 0x1158 ∧
        t.getMem 0xb2000 = 0x1020 ∧ t.getMem 0xb2008 = 0 ∧
        ∀ i, i < 412 → Triple t i ((Top.triples ls).getD i default)) := by
  obtain ⟨u,s,start,inv,out,_⟩ := TopCall.keygen_leaves sg vf sk
  refine (SimRun.steps_then start (keygen inv out)).conseq le_rfl ?_
  rintro t ls _ ⟨c,⟨blocks,cycles,post⟩,_,rfl⟩ -
  exact ⟨by change 0+c.blocks = _; rw [blocks],by change 12+c.cycles = _; rw [cycles],post⟩

#print axioms initial
#print axioms prices
#print axioms leaves
#print axioms keygen
end Alias29.U2752.Keygen.LeafSim
