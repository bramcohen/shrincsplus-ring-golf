import SignLogOwnerPaths2752
import SignLogOwnerZero2752

/-! A zero return takes the miss branch in both executions. Only
the mode register needs comparing before the two jumps. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.OwnerPath (Height resume)
open Issue (Prefix ownerStop)
open Issue.Opening (Branches MissBranches miss missed)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {im : Image} {h : Hash} {s t u v : MachineState} {i j b : ℕ}

theorem OwnerPaths.zero (code : Branches im) (branches : MissBranches im)
    (left : Prefix im h ownerStop s u i) (right : Prefix im h ownerStop t v j)
    (l m : Height) (pc : u.pc = resume l) (pc' : v.pc = resume m)
    (no : u.getReg .x10 = 0) (no' : v.getReg .x10 = 0)
    (stack : u.getReg .x2 = 0x18d0) (frame : LowerFrame s u)
    (mode : u.getReg .x5 = v.getReg .x5)
    (cost : i+4 ≤ b) (room : j+4 ≤ CYCLE_LIMIT) : OwnerPaths im h s t b := by
  have a := miss branches code l u h pc no
  have a' := miss branches code m v h pc' no'
  have saved : LowerFrame s (missed u) :=
    ⟨fun x hx => frame.route x hx,fun x hx => frame.log x hx⟩
  exact ⟨_,_,_,_,left.trans a,right.trans a',Or.inr
    ⟨⟨rfl,stack,saved,cost⟩,⟨rfl,mode,no.trans no'.symm⟩,room⟩⟩

#print axioms OwnerPaths.zero
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
