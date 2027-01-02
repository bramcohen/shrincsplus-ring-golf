import HT3RootReturn2752
import SignEntry2752
import SignSaveTop

/-! The signer follows both selected subtrees in the incoming root
heap. The scratch copy uses 822 records, leaving the original records
and everything outside the copy area unchanged. -/
namespace Alias29.U2752.HT3.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (First NoRows)
open TopBatch (prepared)
open Signer (image)
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

variable {s t u : MachineState} {ra : Word} {m n i j : Nat} {src : Nat → Word}

def sources (s : MachineState) (i j : Nat) := Signer.SaveTop.source (chosen s i j)
def Readable (s : MachineState) (i j : Nat) :=
  ∀ k, 2 ≤ k → k < 824 → Signer.SaveTop.Source (sources s i j k)

theorem aligned (v : Readable s i j) : Aligned s i j := by
  have sel := Signer.SaveTop.selected (s := chosen s i j) v
  have l := (v 2 (by decide) (by decide)).align
  have r := (v 3 (by decide) (by decide)).align
  unfold sources at l r
  rw [← sel.left] at l
  rw [← sel.right] at r
  exact ⟨l,r⟩

theorem Accepted.source (out : Accepted s t ra m n i j) :
    Signer.SaveTop.source t = sources s i j := by
  unfold sources
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    conv_lhs => rw [Signer.SaveTop.source]
    conv_rhs => rw [Signer.SaveTop.source]
    split
    · rw [out.x17,out.x18]; rfl
    · rw [ih (k/2) (by omega),MachineState.getMem,out.mem]; rfl

theorem Accepted.selected (out : Accepted s t ra m n i j) (v : Readable s i j) :
    Signer.SaveTop.Selected (t.setPC 0x1018) (sources s i j) := by
  rw [← out.source]
  have sel := Signer.SaveTop.selected (s := t) (by rw [out.source]; exact v)
  exact ⟨sel.left,sel.right,sel.valid,sel.children⟩

theorem saved_of_mem {k : Nat} (eq : t.mem = s.mem)
    (saved : Signer.SaveTop.Saved t u src k) : Signer.SaveTop.Saved s u src k := by
  have same (a : Word) : t.getMem a = s.getMem a := by rw [MachineState.getMem,eq]; rfl
  exact ⟨saved.low.trans (same _),saved.high.trans (same _),saved.links,
    fun h => (saved.leaf h).trans (same _)⟩

structure Copied (s t : MachineState) (i j : Nat) : Prop where
  pc : t.pc = 0x107c
  state : t.getReg .x2 = s.getReg .x2
  base : t.getReg .x3 = 0x50000
  index : t.getReg .x4 = 824
  leftPtr : t.getReg .x17 = left s i
  rightPtr : t.getReg .x18 = right s j
  regs : RegsPreserved (clobber ++ Signer.SaveTop.touched) s t
  frame : Signer.SaveTop.Frame s t
  saved : ∀ k, 2 ≤ k → k < 824 → Signer.SaveTop.Saved s t (sources s i j) k

theorem Copied.prior (out : Copied s t i j) (a : Word) (lo : 0x80000 ≤ a.toNat) :
    t.getMem a = s.getMem a := out.frame a (.inr (by omega))

def copyCost (n i j : Nat) := successCost n i j + 1 + 14382

theorem signer_hit (h : Ready s 0x5808 0x1010 m n)
    (first : First (prepared s) m n i j) (v : Readable s i j) :
    ∃ t, Steps image s (copyCost n i j) (copyCost n i j) t ∧ Copied s t i j ∧
      ∃ u, Steps image s (successCost n i j) (successCost n i j) u ∧
        Accepted s u 0x1010 m n i j ∧
        Steps image u (1+14382) (1+14382) t := by
  obtain ⟨u,scan,out⟩ := accept TopBatch.signer_batch TopCall.signer h first (aligned v)
  have next := Signer.Entry.selected (t := u) out.pc (by rw [out.flag]; decide)
  obtain ⟨t,save,done⟩ := Signer.SaveTop.run rfl (out.selected v)
  refine ⟨t,(scan.trans next).trans save,⟨done.pc,done.state.trans (out.regs .x2 (by decide)),
    done.base,done.index,(done.regs _ (by decide)).trans out.x17,
    (done.regs _ (by decide)).trans out.x18,?_,?_,?_⟩,u,scan,out,next.trans save⟩
  · have kept : RegsPreserved clobber s (u.setPC 0x1018) := out.regs
    exact kept.trans done.regs (by decide) (by decide)
  · intro a away
    refine (done.frame a away).trans ?_
    change u.getMem a = s.getMem a
    rw [MachineState.getMem,out.mem]; rfl
  · intro k lo hi
    exact saved_of_mem out.mem (t := u.setPC 0x1018) (done.saved k lo hi)

theorem signer_miss (h : Ready s 0x5808 0x1010 m n) (none : NoRows (prepared s) m n) :
    ∃ t, Steps image s (missCost m n) (missCost m n) t ∧ Returned s t 0x1010 0 (0,0) ∧
      ∀ hash fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+(missCost m n+5)) s) =
        ⟨.failure,Signer.Scan.halt (t.setPC 0x136c),missCost m n+5,0⟩ := by
  obtain ⟨t,run,out⟩ := miss TopBatch.signer_batch TopCall.signer h none
  refine ⟨t,run,out,fun hash fuel => ?_⟩
  rw [show fuel+(missCost m n+5) = fuel+5+missCost m n by omega,
    run.execute,evalWithAnswerFn_map,Signer.Entry.failure out.pc out.flag]
  rfl

/-- On a miss no subtree bounds are needed. A hit copies exactly
the subtrees selected by the first equal pair in the original lists. -/
theorem signer (h : Ready s 0x5808 0x1010 m n)
    (valid : ∀ i j, First (prepared s) m n i j → Readable s i j) :
    (NoRows (prepared s) m n ∧ ∃ t, Returned s t 0x1010 0 (0,0) ∧
      ∀ hash fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+(missCost m n+5)) s) =
        ⟨.failure,Signer.Scan.halt (t.setPC 0x136c),missCost m n+5,0⟩) ∨
    ∃ i j t, First (prepared s) m n i j ∧
      Steps image s (copyCost n i j) (copyCost n i j) t ∧ Copied s t i j := by
  rcases TopCombine.choose (prepared s) m n with none|⟨i,j,hit⟩
  · obtain ⟨t,_,out,fail⟩ := signer_miss h none
    exact .inl ⟨none,t,out,fail⟩
  · obtain ⟨t,run,out,_⟩ := signer_hit h hit (valid i j hit)
    exact .inr ⟨i,j,t,hit,run,out⟩

#print axioms Accepted.source
#print axioms signer_hit
#print axioms signer_miss
#print axioms signer
end Alias29.U2752.HT3.Root
