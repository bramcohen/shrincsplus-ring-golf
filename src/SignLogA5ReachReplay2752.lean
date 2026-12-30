import SignLogA5ReachMeter2752

/-! Keep both ordinary costs at a single chain call. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (query_word)
open Signer.MenuChain (Path Triple query packet Prepared)
open Uniform2752.Digest (Place)
open Issue (ownerStop)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {s t u : MachineState} {n b c m d : ℕ} {q : Hash} {p : Place}

private theorem plainSteps (a : Path q s n b c t) (none : b = 0) :
    Steps Signer.image s n c t := by
  induction a with
  | steps run => exact run
  | request => contradiction
  | trans l r ih jh => exact (ih (by omega)).trans (jh (by omega))

def CostOne (q : Hash) (s t : MachineState) (n c : ℕ) :=
  ∃ w i j a b, Steps Signer.image s i a w ∧
    fetch Signer.image w = some (.base .ECALL) ∧ w.getReg .x5 = 0 ∧
    hashArgumentsValid w = true ∧
    Steps Signer.image (writeHash w (q (hashInput w))) j b t ∧ n = i+1+j ∧ c = a+b ∧ (hashInput w).blocks = 1

theorem costOne (a : Path q s n b c t) (one : b = 1) : CostOne q s t n c := by
  induction a with
  | steps => contradiction
  | request op mode valid block => exact ⟨_,0,0,0,0,.refl _,op,mode,valid,.refl _,rfl,rfl,block⟩
  | @trans s u t i j l r a b first last ih jh =>
    by_cases e : l = 0
    · obtain ⟨w,x,y,f,g,before,op,mode,valid,after,eq,cost,block⟩ := jh (by omega)
      exact ⟨w,i+x,y,a+f,g,(plainSteps first e).trans before,op,mode,valid,after,by omega,by omega,block⟩
    · obtain ⟨w,x,y,f,g,before,op,mode,valid,after,eq,cost,block⟩ := ih (by omega)
      exact ⟨w,x,y+j,f,g+b,before,op,mode,valid,after.trans (plainSteps last (by omega)),by omega,by omega,block⟩

theorem replayPaid {hdr tag : Word} {x y : Triple} {k : ℕ}
    (a : Path q s n 1 c t) (prep : Steps Signer.image s m d u)
    (op : fetch Signer.image u = some (.base .ECALL))
    (op' : fetch image u = some (.base .ECALL)) (packet : Prepared s u hdr tag x y)
    (h : Header p hdr) (start : Walk.ownerCheck blocks m s.pc)
    (stop : ¬ Direct.inside Issue.OwnerExit.windows u.pc) (go : ¬ ownerStop u)
    (len : n = m+1+k) (post : Walk.ownerCheck blocks k (u.pc+4))
    (out : ¬ Direct.inside Issue.OwnerExit.windows t.pc) :
    Meter q p s t n 1 (c-n) := by
  have trace := replay (k := k) a prep op op' packet h start stop go len post out
  obtain ⟨w,i,j,f,g,before,old,mode,valid,after,eq,cost,block⟩ := costOne a rfl
  obtain ⟨same,count⟩ := sameCall before prep old op
  subst w i
  have first := Walk.ownerSteps oldCode newCode start before le_rfl
  have last := Walk.ownerSteps oldCode newCode post after (by omega)
  have le := first.le_cycles
  have bound := last.le_cycles
  refine ⟨trace,?_,n,trace.1,by omega⟩
  intro P ok
  have tail : FixedSegment image q P (writeHash u (q (hashInput u))) 0 g :=
    .steps last (.next ok)
  have paid := FixedSegment.steps first (FixedSegment.hash op' mode valid tail)
  exact paid.weaken (by omega) (by omega)

#print axioms plainSteps
#print axioms costOne
#print axioms replayPaid
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain
