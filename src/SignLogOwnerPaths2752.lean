import SignLogOwnerFinish2752
import SignLogRetryStages2752

/-! Compare owner paths from different starting states. The two runs
can take different numbers of steps. Only the physical failure needs
to preserve the retry memory. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Issue (Prefix Finish ownerStop observe packedState)
open Issue.Opening (Typed Layout TailCode packed_fetch)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def OwnerPaths (im : Image) (h : Hash) (s t : MachineState) (b : ℕ) : Prop :=
  ∃ u v i j, Prefix im h ownerStop s u i ∧ Prefix im h ownerStop t v j ∧
    ((Typed u ∧ Typed v ∧ i+84845 ≤ b ∧ j+84845 ≤ CYCLE_LIMIT) ∨
     (Miss s u .owner i b ∧ Finish u v ∧ j ≤ CYCLE_LIMIT))

variable {im : Image} {h : Hash} {s t w : MachineState} {b k d : ℕ}

theorem OwnerPaths.prepend (paths : OwnerPaths im h s t b)
    (first : Prefix im h ownerStop w s k) (fr : LowerFrame w s) (cost : k+b ≤ d) :
    OwnerPaths im h w t d := by
  obtain ⟨u,v,i,j,left,right,result⟩ := paths
  refine ⟨u,v,k+i,j,first.trans left,right,?_⟩
  rcases result with ⟨x,y,le,room⟩ | ⟨miss,same,room⟩
  · exact Or.inl ⟨x,y,by omega,room⟩
  · exact Or.inr ⟨⟨miss.pc,miss.stack,fr.trans miss.frame,
      (Nat.add_le_add_left miss.cost k).trans cost⟩,same,room⟩

theorem OwnerPaths.result (paths : OwnerPaths im h s t b) (shared : Layout im)
    (tail : TailCode im) (small : b ≤ CYCLE_LIMIT) :
    let x := observe im h ownerStop CYCLE_LIMIT s
    let y := observe im h ownerStop CYCLE_LIMIT t
    (Finish x.1 y.1 ∧ x.2 ≤ b) ∧
      ((∃ z, y.1 = packedState z) ∨ Miss s x.1 .owner x.2 b) := by
  dsimp only
  obtain ⟨u,v,i,j,left,right,result⟩ := paths
  rcases result with ⟨x,y,le,room⟩ | ⟨miss,same,room⟩
  · obtain ⟨z,eq,_⟩ := Typed.end_at shared tail y right room
    exact ⟨Typed.finish shared tail x y left right le small room,Or.inl ⟨z,eq⟩⟩
  · have pc : u.pc = 0x8ce8 := miss.pc
    have pc' : v.pc = 0x8ce8 := same.pc.symm.trans pc
    rw [left.finish (Or.inl (Or.inl pc)) (miss.cost.trans small),
      right.finish (Or.inl (Or.inl pc')) room]
    exact ⟨⟨same,miss.cost⟩,Or.inr miss⟩

#print axioms OwnerPaths.prepend
#print axioms OwnerPaths.result
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
