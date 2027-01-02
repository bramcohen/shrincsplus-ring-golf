import LeafAllGroup
import TreeLeafPrf2752

/-! Join both HT3 PRF loops to the coefficient converter. The PRF
postcondition provides every register used by a complete leaf group. -/

namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

def prologue : Mode → Word | .keygen => 5956 | .sign => 24068

theorem prf_at (m : Mode) : CodeAt m.image (prologue m) TreeLeaf.code := by
  cases m with
  | keygen => exact TreeLeaf.keygen_at
  | sign => exact TreeLeaf.signer_at

variable {m : Mode} {s t : MachineState} {g : Nat} {seed : BitVec 128}
  {answers : List (BitVec 256)}

theorem CoeffEntry.of_prf (q : TreeLeaf.Coefficients (prologue m) s g answers) :
    CoeffEntry m s g := by
  have pc : prologue m + 184 = LeafPoly.coefficient (signed m) := by cases m <;> rfl
  have ptr : TreeLeaf.dst (TreeLeaf.calls g) = LeafPoly.limb (limbs g) := by
    unfold TreeLeaf.dst TreeLeaf.calls LeafPoly.limb limbs TreeLeaf.size LeafMark.size
    congr 1
    omega
  exact ⟨⟨⟨q.answers, q.radix, q.middle, q.high, q.divisor⟩,
    q.pc.trans pc, q.src, q.stop.trans ptr, q.coefs, q.digits⟩,
    q.triples, q.leaf, q.zero, q.leaves, q.bytes, q.position⟩

def throughCost (g : Nat) :=
  (TreeLeaf.groupCost g).add ⟨conversionSteps g, conversionCycles g, 0, 0⟩

/-- From an actual group head, execute the PRF queries and every
coefficient pass up to the first leaf instruction. -/
theorem through (ready : TreeLeaf.Ready (prologue m) s g) (hg : g < 35)
    (sk : TreeLeaf.Seed s seed) :
    SimRun m.image s (TreeLeaf.queries seed g) (throughCost g).steps (fun t as k =>
      ∃ u, TreeLeaf.Coefficients (prologue m) u g as ∧ TreeLeaf.Preserved s u g ∧
        Converted m u t g ∧ k = throughCost g) := by
  have prefixRun := TreeLeaf.run_group (prf_at m) ready hg sk
  refine prefixRun.then_steps_var (M := conversionSteps g) ?_
  rintro u as k ⟨q, kept, rfl⟩ -
  obtain ⟨t, trace, done⟩ := convert (CoeffEntry.of_prf q)
  exact ⟨_,_,t,le_rfl,trace,u,q,kept,done,rfl⟩

/-- Run all leaves directly from the PRF exit. No additional
machine-state or arithmetic premises are needed. -/
theorem from_prf (q : TreeLeaf.Coefficients (prologue m) s g answers)
    (hg : g < 35) (h : Hash) :
    ∃ t, Runs m h s t (groupSteps m g) (groupCycles m g) (groupCalls g) ∧
      Group m h s t g := group (CoeffEntry.of_prf q) hg h

theorem full_cost (hg : g < 34) : throughCost g = ⟨117362, 173645, 13, 13⟩ := by
  have h : TreeLeaf.size g = 12 := full_size hg
  simp only [throughCost, TreeLeaf.groupCost, TreeLeaf.capStep, TreeLeaf.calls,
    conversionSteps, conversionCycles, limbs, digits, full_size hg, h, if_neg (show g ≠ 34 by omega)]
  decide

theorem short_cost : throughCost 34 = ⟨16353, 24564, 5, 5⟩ := by decide

end Alias29.U2752.LeafAll
