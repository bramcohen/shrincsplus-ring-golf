import SignLogOwnerCut2752
import SignLogOwnerLayout2752
import SignLogOwnerDecide2752

/-! Allow the local refusals to occur at different cuts. Either both
callbacks are typed or both sides reach the failure log. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Issue (Prefix ownerStop)
open Issue.Opening (Typed owner_cut log_not_issued log_layout tail_code)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {h : Hash} {v s u w t : MachineState} {p : Place} {r : Salt} {a : BitVec 256}
    {target i j b k l : ℕ}

theorem OwnerChoice.cuts
    (left : Prefix image h ownerStop s u i)
    (right : Prefix image h ownerStop (ownerStart v r a p target) w j)
    (x : RetryCut u .owner k) (y : RetryCut w .owner l)
    (stack : u.getReg .x2 = 0x18d0) (frame : LowerFrame s u)
    (cost : i+(k-45) ≤ b) (room : j+(l-45) ≤ CYCLE_LIMIT) :
    OwnerChoice h v s r a p target b := by
  obtain ⟨m,run,pc,base,saved⟩ := owner_cut h x rfl
  obtain ⟨z,path,endPC,_,_⟩ := owner_cut h y rfl
  unfold OwnerChoice
  constructor
  · intro hit
    have yes := Issue.owner_issue (h := h) (v := v) (r := r) (a := a) (p := p)
      (target := target) hit
    have model := (Issue.owner_result (right.trans path) (Or.inl (Or.inl endPC)) room).1
    rw [model,log_not_issued z endPC] at yes
    contradiction
  · intro _
    exact ⟨m,_,left.trans run,pc,base.trans stack,frame.trans saved,cost⟩

def PairedStop (h : Hash) (s t : MachineState) (b : ℕ) : Prop :=
  ∃ u w i j, Prefix image h ownerStop s u i ∧ Prefix image h ownerStop t w j ∧
    ((Typed u ∧ Typed w ∧ i+84845 ≤ b ∧ j+84845 ≤ CYCLE_LIMIT) ∨
      ∃ k l, RetryCut u .owner k ∧ RetryCut w .owner l ∧
        u.getReg .x2 = 0x18d0 ∧ LowerFrame s u ∧ i+(k-45) ≤ b ∧ j+(l-45) ≤ CYCLE_LIMIT)

theorem PairedStop.choice (pair : PairedStop h s (ownerStart v r a p target) b) :
    OwnerChoice h v s r a p target b := by
  obtain ⟨u,w,i,j,left,right,alt⟩ := pair
  rcases alt with ⟨x,y,cost,room⟩ | ⟨k,l,x,y,stack,frame,cost,room⟩
  · exact OwnerChoice.selected log_layout tail_code left right x y cost room
  · exact OwnerChoice.cuts left right x y stack frame cost room

#print axioms OwnerChoice.cuts
#print axioms PairedStop.choice
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
