import SignLogHT3SliceCode2752
import SignLogHT3SliceTrace2752
import HT3Matched2752
import TopCall2752

/-! See docs/reduction/SignLogHT3SliceEntry2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Asked (calls)
set_option autoImplicit false

def topWindow := window image 0x5808

def topCut (s : MachineState) := s.pc = 0x11cc ∨ s.pc = 0x1238

theorem top_blocks (c : HT3.Matched.Blocks image 0x5808) :
    HT3.Matched.Blocks topWindow 0x5808 := by
  refine ⟨window_code ?_ c.hash,window_code ?_ c.twins,window_code ?_ c.scan,
    window_code ?_ c.batch.batch,?_⟩
  · decide
  · decide
  · decide
  · decide
  · unfold TopCombine.Code
    exact window_code (by decide) c.batch.combine

theorem top_call (c : TopCall.Code image 0x5808) : TopCall.Code topWindow 0x5808 :=
  ⟨window_code (by decide) c.enter,window_code (by decide) c.exit⟩

private theorem top_clear (u : MachineState) (lo : (0x5808 : Word).toNat ≤ u.pc.toNat) :
    u.pc ≠ 0x1010 ∧ ¬ topCut u := by
  constructor
  · intro e; rw [e] at lo; exact absurd lo (by decide)
  · rintro (e|e) <;> rw [e] at lo <;> exact absurd lo (by decide)

variable {s u : MachineState} {M d : Nat} {α : Type} {h : Hash}
  {A : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}

theorem top_path (h : Hash) (size : image.code.length = 8006)
    (sim : SimRun topWindow s A M P)
    (ret : ∀ t a c, P t a c → c.steps ≤ M → t.pc = 0x1010) :
    ∃ t c n, P t (evalWithAnswerFn h A) c ∧ c.steps ≤ M ∧ n ≤ M ∧
      Path h topCut s t n (calls h A) := by
  have code : CodeAt image 0x5808 (suffix image 0x5808) :=
    suffix_at (by decide) (by decide) (by rw [size]; decide)
  exact path_of_sim h code top_clear sim ret

theorem top_priced {post : MachineState → Prop} {qs : List Query}
    (start : Path h topCut u s d qs) (size : image.code.length = 8006)
    (sim : SimRun topWindow s A M P)
    (ret : ∀ t a c, P t a c → c.steps ≤ M → t.pc = 0x1010)
    (price : FixedSegment image h post u 609051 4408522852)
    (ends : ∀ v, post v → v.pc = 0x1010) :
    ∃ t c k, P t (evalWithAnswerFn h A) c ∧ c.steps ≤ M ∧ k ≤ 4416094483 ∧
      Path h topCut u t k (qs ++ calls h A) := by
  obtain ⟨t,c,n,ok,le,_,path⟩ := top_path h size sim ret
  have all := start.trans path
  exact ⟨t,c,d+n,ok,le,all.priced price ends,all⟩

#print axioms top_blocks
#print axioms top_call
#print axioms top_path
#print axioms top_priced
end Alias29.U2752.SignerLog.HT3Return
