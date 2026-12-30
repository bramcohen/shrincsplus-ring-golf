import SignLogRetainedFinalMark2752

/-! See SignLogRetainedMarks2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open LowerLeaf (chains rounds slot markAddr slot_lt mark_nat buf_range earlierMark
  AtMark Turn ViaMarks Body Chain Via SmallAcc)
open LeafMark (live endpointAddr)
open PairWrite (Node Ends)
variable {l : Layer} {d k j n : ℕ} {s t u v : MachineState} {h : Hash}
  {F : ℕ → PairWrite.Node → PairWrite.Node} {P : MachineState → Prop} {X Z : PairWrite.Node}
open Alias29.Images Alias29.Images.FieldTree
variable {i coeff : ℕ}

theorem MarkLaw.chain (law : MarkLaw l h d P F) (hd : d < chains l)
    (q : Chain l h 0 n d s t)
    (coeffs : LeafPoly.Coefficients s n coeff) (ix : s.getReg .x27 = BitVec.ofNat 64 i)
    (hi : i < 12) (digit : s.getReg .x9 = BitVec.ofNat 64 d)
    (ready : ∀ a, LowerLeaf.PacketExit l s a → P a)
    (rest : Via l h 0 n (d+1) t u) :
    ∃ Z, EndRead u d Z ∧ SavedRuns l d F u Z := by
  obtain ⟨v,_,_,pack,val,body⟩ := q.setup
  have small : SmallAcc v := by
    have point : LeafPoly.evalPoint s = BitVec.ofNat 64 (22*i+d+1) := by
      rw [LeafPoly.evalPoint,ix,digit,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul] <;> rfl
    have hx : 22*i+d+1 < 2^32 := by have := LowerLeaf.max_chains l; omega
    unfold SmallAcc
    rw [val,point,LeafPoly.horner_exact _ hx _ _ coeffs]
    have lt := polyAt_lt (22*i+d+1) (coefsOf n coeff)
    rw [LeafPoly.value_encode (lt.trans (by decide : P_F < 2^192))]
    exact lt.trans (by decide)
  obtain ⟨Z,endpoint,marks⟩ := law.body hd body (ready v pack) small
  exact ⟨Z,endpoint.after hd rest,marks.after hd rest⟩

#print axioms MarkLaw.chain
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
