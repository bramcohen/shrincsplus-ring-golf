import SignLogOwnerPaths2752
import SignLogOwnerReport2752

/-! Turn the paired owner paths into the physical endpoint report
consumed after the final reveal. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Issue (Finish haltRun ownerStop packedState)
open Issue.Opening (Layout TailCode packed_fetch packed_on Typed)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {h : Hash} {s v : MachineState} {p : Place} {r : Salt}
    {a : BitVec 256} {target b : ℕ}

theorem OwnerPaths.report
    (paths : OwnerPaths image h s (ownerStart v r a p target) b)
    (shared : Layout image) (tail : TailCode image) :
    OwnerReport h v s r a p target b := by
  obtain ⟨u,w,i,j,left,right,result⟩ := paths
  rcases result with ⟨x,y,le,room⟩ | ⟨miss,same,room⟩
  · obtain ⟨t,n,run,cap,pc,ok⟩ := Typed.path shared x h
    have full := (left.trans run).trans (packed_on tail pc ok)
    obtain ⟨z,eq,_⟩ := Typed.end_at shared tail y right room
    have model : (haltRun h (ownerStart v r a p target)).1 = packedState z := eq
    refine ⟨_,_,full,Or.inr ⟨packed_fetch tail t,rfl⟩,by omega,?_,?_⟩
    · rw [model]
      exact ⟨rfl,rfl,rfl⟩
    intro no
    unfold owner at no
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at no
    change (if issued (haltRun h (ownerStart v r a p target)).1 then some () else none) =
      none at no
    rw [model,issued,packed_fetch tail z] at no
    exact absurd no (by change ¬ (some () = (none : Option Unit)); decide)
  · have pc : u.pc = 0x8ce8 := miss.pc
    have model := (Issue.owner_result right (Or.inl (Or.inl (same.pc.symm.trans pc))) room).1
    refine ⟨u,i,left,Or.inl (Or.inl pc),miss.cost,?_,fun _ => miss⟩
    rw [model]
    exact same

#print axioms OwnerPaths.report
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
