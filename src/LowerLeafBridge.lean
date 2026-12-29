import LowerLeafAllCore

/-! Connect the actual lower leaf builders to the lower tree prologue.
The seven entry instructions, every group and the final return are
all included in the exact trace carried by Loaded. -/
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerLeaf.All (Built)
open LowerLeaf (Exact)
open Signer.Scan.RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1100000

variable {h : Hash} {s t u : MachineState}

namespace Signer.Scan.Attached.Route.LowerCall
open Uniform2752.Digest (Place)
variable {l : Layer} {A : Word → Prop} {old decoded : MachineState} {p : Place}
  {n b seekPrice : Nat} {I : MachineState → Nat → Prop}

def Loaded (l : Layer) (h : Hash) (s t : MachineState) : Prop :=
  ∃ a k c, LowerFrames.Leaf l (resultPC l) s a ∧ Exact h a t k c (LowerLeaf.All.blocks l) ∧
    c ≤ LowerLeaf.All.cycleBound l ∧ Built l h a t

theorem leaves_exact {a : MachineState} (h : Hash) (sp : s.getReg .x2 = 0x18d0)
    (enter : LowerFrames.Leaf l (resultPC l) s a) :
    ∃ t k c, Exact h a t k c (LowerLeaf.All.blocks l) ∧ c ≤ LowerLeaf.All.cycleBound l ∧
      LeafReturn l a t ∧ Loaded l h s t := by
  have pc : a.pc = LowerLeaf.base l := enter.pc.trans (by cases l <;> rfl)
  obtain ⟨t,k,c,path,price,out⟩ :=
    LowerLeaf.All.build h pc ((enter.kept _ (by decide)).trans sp)
  refine ⟨t,k,c,path,price,?_,a,k,c,enter,path,price,out⟩
  refine ⟨?_,out.stack,out.fixed _ (by unfold LowerLeaf.All.Protected; decide),
    out.fixed _ (by unfold LowerLeaf.All.Protected; decide),out.fixed _ (.inl (by decide)),?_⟩
  · rw [out.pc,enter.ret]
    cases l <;> decide
  · intro x hx
    apply out.fixed
    unfold Safe at hx
    unfold LowerLeaf.All.Protected
    omega

theorem leaves (h : Hash) (l : Layer) (sp : s.getReg .x2 = 0x18d0) :
    Leaves h l s (Loaded l h s) (LowerLeaf.All.blocks l) := by
  intro a enter
  obtain ⟨t,k,c,path,_,out,loaded⟩ := leaves_exact h sp enter
  exact ⟨t,_,path.ring,le_rfl,out,loaded⟩

theorem run_with_leaves (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (tab : allCounts (Bitmap.mem s))
    (start : Begin l s (Loaded l h s) I seekPrice) (search : Search h p l I) :
    ∃ t k, Run h s t k ∧ k ≤ LowerLeaf.All.blocks l + seekPrice + (LowerFrames.offers l).toNat ∧
      Report A p l s t ∧ Preserved s t :=
  run req ok tab (leaves h l req.base) start search

#print axioms leaves_exact
#print axioms leaves
#print axioms run_with_leaves
end Signer.Scan.Attached.Route.LowerCall
end Alias29.U2752
