import SignLogOwnerShort2752
import SignLogOwnerExit2752
import SignOwnerOfferHash

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer
open SignerLog (image)
open SignerLog.Scan
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

def before (l : Tree) : Walk.Blocks :=
  [(l.base,code.take 22),(0x20ec,packetCode)]

theorem before_old (l : Tree) : Walk.Placed Signer.image (before l) := by
  cases l <;> refine ⟨?_,?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem before_new (l : Tree) : Walk.Placed image (before l) := by
  cases l <;> refine ⟨?_,?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem enter {l : Tree} {s : MachineState} (h : Hash) (pc : s.pc = l.base)
    (ctrl : s.getReg .x3 = 0x100000) (sp : s.getReg .x2 = 0x18d0)
    (more : count s ≠ 0) (pair : Pair (regs s)) :
    ∃ u, Prefix image h ownerStop s u 40 ∧ Answered l s u (h (query s)) := by
  obtain ⟨u,pre,pos,_,_,_,_,_⟩ := check pc ctrl
  obtain ⟨t,all,called⟩ := submit pc ctrl more pair
  obtain ⟨c,run⟩ := Walk.remove (j := 20) pre all rfl
  obtain ⟨pkt,op⟩ := called.packet_run sp
  have first : Walk.ownerCheck (before l) 2 s.pc := by rw [pc]; cases l <;> decide +kernel
  have rest : Walk.ownerCheck (before l) 20 u.pc := by
    rw [pos,if_neg more]; cases l <;> decide +kernel
  have pack : Walk.ownerCheck (before l) 17 t.pc := by rw [called.pc]; cases l <;> decide +kernel
  have a := Walk.ownerSteps (before_old l) (before_new l) first pre le_rfl
  have b := Walk.ownerSteps (before_old l) (before_new l) rest run le_rfl
  have d := Walk.ownerSteps (before_old l) (before_new l) pack pkt le_rfl
  have atHash : (packet t).pc = 0x2130 := rfl
  have path := TargetStages.Issue.OwnerExit.stopped h ((a.trans b).trans d)
    (by rw [atHash]; decide)
  have words : CodeAt image 0x20ec packetCode := (before_new l).2.1
  have go : ¬ ownerStop (packet t) := by unfold ownerStop; rw [atHash]; decide
  have fetchCall : fetch image (packet t) = some (.base .ECALL) :=
    (CodeAt.fetch_at words 17 0x73 rfl _ atHash).trans rfl
  have ask := Prefix.hash (h := h) go fetchCall op.mode op.valid
  rw [op.input] at ask
  exact ⟨_,path.trans ask,called.answered _⟩

#print axioms before_old
#print axioms before_new
#print axioms enter
end Alias29.U2752.LogCap.OwnerPass
