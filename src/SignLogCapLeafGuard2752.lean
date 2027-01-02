import SignLogCapBuilder2752
import SignLogLeafGuard2752
import SignLogLinear2752

/-! See docs/reduction/FreshLeafLaunchGuard2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer treePC resultPC)
open Signer.Scan.Attached.Route (Request)
open SignerLog (image)
open SignerLog.Leaf (lowerPhaseGuard lowerPhaseGuard_excludes)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open LowerLeaf.All (blocks)
open Uniform2752.Digest (Place)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem launch_excludes (l : Layer) (u : MachineState)
    (lo : (treePC l).toNat ≤ u.pc.toNat) (hi : u.pc.toNat < (treePC l).toNat + 16) :
    ¬ lowerPhaseGuard l u := by
  intro hit
  cases l <;> rcases hit with pc | pc <;> rw [pc] at lo hi <;>
    first | exact (of_decide_eq_false (by rfl)) lo | exact (of_decide_eq_false (by rfl)) hi

theorem built_guarded {old decoded s : MachineState} {n k : ℕ} {l : Layer}
    {A : Word → Prop} {p : Place} (req : Request A old decoded p n k l s) (h : Hash) :
    ∃ u v j, LowerFrames.Leaf l (resultPC l) s u ∧ SignerLog.Leaf.Built l h u v ∧
      FixedSegment image h (Eq v) s (blocks l) (4 + residual l) ∧
      Prefix image h (lowerPhaseGuard l) s v j := by
  obtain ⟨u, run, quiet, leaf⟩ := enter_quiet req.pc (launch_excludes l)
  rw [req.link] at leaf
  have pc : u.pc = LowerLeaf.base l := by rw [leaf.pc]; cases l <;> rfl
  have sp := (leaf.kept .x2 (by decide)).trans req.base
  obtain ⟨v,tr,k',o,trace,len,cost,out,path⟩ :=
    SignerLog.Leaf.guarded_build h pc sp (lowerPhaseGuard_excludes l)
  refine ⟨u,v,4+k',leaf,out,.steps run (trace.fixed.weaken len.le ?_),
    (quiet.sound h).1.trans path⟩
  unfold residual
  omega

#print axioms built_guarded
end Alias29.U2752.LogCap
