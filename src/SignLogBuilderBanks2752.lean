import LowerLeafBankProof
import SignLogLeafBuild2752
import SignMenuRouteFrame

/-! The actual relinked builder preserves the incoming banks and creates
the next one. The chosen index comes from the physical request. -/
namespace Alias29.U2752.SignerLog.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Attached (Layer lower resultPC)
open Attached.Route (Request row row_bound)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {s t u old decoded : MachineState} {l : Layer} {h : Hash}
  {A : Word → Prop} {n k : ℕ} {p : Place}

theorem Built.banks (built : Built l h s t)
    (valid : (s.getMem (LowerLeaf.chosen l)).toNat < LowerLeaf.count l)
    (top : TopBank s) (prev : incomingBank l s) :
    TopBank t ∧ incomingBank l t ∧ nextBank l t := by
  obtain ⟨v,base,rfl⟩ := built.origin
  have start : incomingBank l (s.setReg .x1 0) := by cases l <;> exact prev
  obtain ⟨good,kept,fresh⟩ := base.banks valid top start
  refine ⟨good,?_,fresh⟩
  cases l <;> exact kept

theorem requestBanks (req : Request A old decoded p n k l s)
    (lead : LowerFrames.Leaf l (resultPC l) s u) (built : Built l h u t)
    (top : TopBank s) (prev : incomingBank l s) :
    TopBank t ∧ incomingBank l t ∧ nextBank l t := by
  have frame : BankFrame s u := by
    intro a lo _
    apply lead.mem <;> rintro rfl <;> exact absurd lo (by decide)
  refine built.banks ?_ (frame.top top) (frame.incoming prev)
  have lt := Signer.Scan.Attached.Route.row_bound p l
  rw [lead.mem (LowerLeaf.chosen l) (by cases l <;> decide) (by cases l <;> decide),
    show LowerLeaf.chosen l = Lower.rowSlot (lower l) by cases l <;> rfl,
    req.toSaved.row_index,HT3.word,BitVec.toNat_ofNat,
    show LowerLeaf.count l = Lower.limit (lower l) by cases l <;> rfl]
  exact lt_of_le_of_lt (Nat.mod_le _ _) lt

#print axioms Built.banks
#print axioms requestBanks
end Alias29.U2752.SignerLog.Leaf
