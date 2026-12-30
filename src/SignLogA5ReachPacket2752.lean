import SignLogOwnerEnter2752
import SignLogOfferCost2752
import SignLogA5ReachSpend2752
import SignLogCapIssueCallback2752

/-! Physical packet with an exact ordinary charge. See A5Reach2752.md. -/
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

open TargetStages.RowWindow (Charge)

theorem billedEnter {l : Tree} {s : MachineState} (h : Hash) (pc : s.pc = l.base)
    (ctrl : s.getReg .x3 = 0x100000) (sp : s.getReg .x2 = 0x18d0)
    (more : count s ≠ 0) (pair : Pair (regs s)) :
    ∃ u, Charge h s u 1 39 ∧ Answered l s u (h (query s)) := by
  obtain ⟨u,pre,pos,_,_,_,_,_⟩ := check pc ctrl
  obtain ⟨t,all,called⟩ := submit pc ctrl more pair
  obtain ⟨c,run,eq⟩ := Offers.subtract (k := 20) pre all rfl
  have ec : c = 20 := by omega
  subst c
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
  refine ⟨_,⟨?_,40,path.trans ask,le_rfl⟩,called.answered _⟩
  intro post ok
  have tail : FixedSegment image h post (writeHash (packet t) (h (query s))) 0 0 :=
    .next ok
  rw [← op.input] at tail
  have call := FixedSegment.hash fetchCall op.mode op.valid tail
  rw [op.input] at call
  exact .steps ((a.trans b).trans d) call

theorem returnCost {l : Tree} {s t : MachineState} {k c : ℕ}
    (pc : s.pc = l.pc 22) (go : s.getReg .x10 ≠ 4)
    (run : Steps image s k c t) (lim : k ≤ 25) : c ≤ 55 := by
  obtain ⟨v,_,pre,_,_⟩ := continued pc go
  by_cases short : k ≤ 15
  · obtain ⟨_,_,eq⟩ := Offers.subtract (k := 15-k) run pre (by omega)
    omega
  obtain ⟨_,steps,eq⟩ := Offers.subtract (k := k-15) pre run (by omega)
  have := Offers.max_cycles steps
  omega

#print axioms billedEnter
#print axioms returnCost
end Alias29.U2752.LogCap.OwnerPass
