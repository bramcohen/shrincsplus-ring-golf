import SignLogCapLowerProduce2752
import SignLogCapLowerDebit2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (seekPC)
open TopSeek (loc incWord stateAddr)
open TopSeek.Deep (matchAt Changed)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {j k step r : ℕ} {s : MachineState}

variable {a : Account} {i : ℕ}

structure Charge (l : Layer) (a : Account) (i step r v : ℕ) : Prop where
  valid : Account.Valid l (a.scan i v)
  blocks : Account.total l (a.scan i v) = Account.total l a
  cost : Account.cost l (a.scan i v) = Account.cost l a + 4*v
  index : (a.scan i v).swept i = start step + r + v
  next : (a.scan i v).swept i ≤ start (step+1)

theorem Bounds.charge (b : Bounds l j k step r s) (pc : s.pc = loc (seekPC l) 24)
    (valid : Account.Valid l a) (deep : i ∈ below l) (child : j = 2*i ∨ j = 2*i+1)
    (cur : a.swept i = start step + r) :
    ∃ t v, Steps SignerLog.image s (18+4*v) (18+4*v) t ∧
      r+v ≤ width step ∧ Charge l a i step r v ∧
      (((a.scan i v).swept i = start (step+1) ∧ t.pc = seekPC l ∧ Changed s t (incWord s)) ∨
        (0 < v ∧ t.pc = loc (seekPC l) (matchAt l) ∧
          Changed s t (replaceWord32 (s.getMem (stateAddr s)) 1
            ((record l j (r+v)).truncate 32)) ∧
          live l j (width step) (record l j (r+v-1)) ∧
          t.getReg .x17 = (if s.getReg .x14 != 0 then record l j (r+v-1)
            else record l k (step/2)) ∧
          t.getReg .x18 = (if s.getReg .x14 != 0 then record l k (step/2)
            else record l j (r+v-1)))) := by
  obtain ⟨t,v,run,bound,limit,cap,result⟩ := b.debit pc
  have eq : capacity l j = side l i := by
    rcases child with rfl | rfl
    · rfl
    · have mem := Finset.mem_Ico.mp deep
      exact siblings l (Finset.mem_Ico.mpr ⟨by omega,mem.2⟩)
  have enough : a.swept i + v ≤ side l i ^ 2 := by
    rw [cur,← eq]
    exact limit.trans cap
  have index : (a.scan i v).swept i = start step + r + v := by simp [Account.scan,cur]
  refine ⟨t,v,run,bound,⟨valid.scan_more enough,rfl,Account.scan_cost deep v,index,
    index.trans_le limit⟩,?_⟩
  rw [index]
  exact result

#print axioms Bounds.charge
end Alias29.U2752.LogHeap.Meter
