import SignLogLiveSegment2752
import SignLogUntilPrefix2752
import StepsVerificationPaths
import HashCallPositive

/-! A priced run reaching its postcondition. See SignLogLiveWalk2752.md. -/
namespace ShrincsGolf.Riscv
open OracleComp OracleSpec RiscvZkvm.Rv64 ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix)
set_option autoImplicit false

namespace LiveSegment
variable {image target : Image} {h : Hash} {post stop : MachineState → Prop}
  {s t : MachineState} {b o k c : Nat}

theorem ordinary (run : Steps image s k c t)
    (site : ∀ v i, fetch image v = some i → ¬ stop v ∧ fetch target v = some i) :
    Prefix target h stop s t k := by
  induction run with
  | refl => exact .refl
  | step op step _ ih =>
    obtain ⟨go,atOp⟩ := site _ _ op
    simpa only [Nat.add_comm 1] using (Prefix.ordinary go atOp step).trans ih

theorem toPrefix (path : LiveSegment image h post s b o)
    (site : ∀ v i, fetch image v = some i → ¬ stop v ∧ fetch target v = some i) :
    ∃ t n, post t ∧ n ≤ b + o ∧ Prefix target h stop s t n := by
  induction path with
  | next hp => exact ⟨_,0,hp,le_rfl,.refl⟩
  | @steps start nextState k cost b o run _ ih =>
    obtain ⟨t,n,hp,le,p⟩ := ih
    have := run.le_cycles
    exact ⟨t,k+n,hp,by omega,(ordinary run site).trans p⟩
  | @hash s b o op mode valid _ ih =>
    obtain ⟨t,n,hp,le,p⟩ := ih
    obtain ⟨go,atOp⟩ := site _ _ op
    have := hashInput_blocks_pos s
    exact ⟨t,1+n,hp,by omega,(Prefix.hash go atOp mode valid).trans p⟩
  | weaken _ hb ho ih =>
    obtain ⟨t,n,hp,le,p⟩ := ih
    exact ⟨t,n,hp,by omega,p⟩

#print axioms ordinary
#print axioms toPrefix
end LiveSegment
end ShrincsGolf.Riscv
