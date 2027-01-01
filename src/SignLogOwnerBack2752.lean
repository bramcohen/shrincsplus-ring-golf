import SignLogOwnerShort2752
import SignLogOwnerExit2752
import SignHT0Return

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer
open Alias29.U2752.Signer.Scan
open SignerLog (image)
open SignerLog.Scan
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000


variable {l : Tree} {s t u v : MachineState} {k c : Nat}

/-- The return code uses one cycle per instruction. Keep both costs
for the fixed-hash owner walk as well as the stopped prefix. -/
def Moved (s t : MachineState) (n : ℕ) := Steps image s n n t

theorem combine (x : Moved s u k) (y : Moved u v c) : Moved s v (k+c) :=
  Steps.trans x y

theorem remove_unit {im : Image} {n j m : Nat} (pre : Steps im s n n u)
    (all : Steps im s m m t) (len : m = n+j) : Steps im u j j t := by
  obtain ⟨c,tail⟩ := Walk.remove pre all len
  have same : ∀ {x y : MachineState} {k b d : Nat},
      Steps im x k b y → Steps im x k d y → b = d := by
    intro x y k b d left
    induction left generalizing d with
    | refl => intro right; cases right; rfl
    | step op act _ ih =>
      intro right
      cases right with
      | step op' act' rest =>
        rw [op] at op'
        cases op'
        rw [act] at act'
        cases act'
        rw [ih rest]
  subst m
  have eq := same (pre.trans tail) all
  exact tail.of_eq rfl (Nat.add_left_cancel eq)

def suffix (l : Tree) : Walk.Blocks :=
  [(l.pc 36,code.drop 36),(l.pc 22,part 22 13)]

theorem suffix_old (l : Tree) : Walk.Placed Signer.image (suffix l) := by
  cases l <;> refine ⟨?_,?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem suffix_new (l : Tree) : Walk.Placed image (suffix l) := by
  cases l <;> refine ⟨?_,?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem tail_run {n : Nat} (ok : Walk.ownerCheck (suffix l) n s.pc)
    (run : Steps Signer.image s k k t) (bound : k ≤ n) : Moved s t k :=
  Walk.ownerSteps (suffix_old l) (suffix_new l) ok run bound

private def reload : Result := (symRun {} (part 22 13) 0x1000 13).get (by decide +kernel)

private theorem reload_ok : symRun {} (part 22 13) 0x1000 13 = some reload :=
  (Option.some_get _).symm

theorem restored (pc : s.pc = l.pc 22) :
    ∃ t, Steps Signer.image s 13 13 t ∧ Steps image s 13 13 t ∧
      t.pc = l.pc 35 ∧ (t.getReg .x9 = 0 ↔ s.getReg .x10 = 4) ∧
      t.getReg .x10 = s.getReg .x10 ∧ Restored s t := by
  let t := post reload s (l.pc 22)
  have run : Steps Signer.image s 13 13 t :=
    Stores.OwnerOffer.run l 22 13 reload_ok (by decide) (by decide) s pc trivial
  have ok : Walk.ownerCheck (suffix l) 13 s.pc := by rw [pc]; cases l <;> decide +kernel
  refine ⟨t,run,Walk.ownerSteps (suffix_old l) (suffix_new l) ok run le_rfl,
    by unfold t; cases l <;> rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  change s.getReg .x10 + 18446744073709551612#64 = (4 : Word) + 18446744073709551612#64 ↔ _
  exact BitVec.add_left_inj _

theorem branch_new (pc : s.pc = l.pc 35) :
    fetch image s = some (.base (.BEQ .x9 .x0 80)) := by
  have placed : CodeAt image (l.pc 35) [0x04048863] := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  exact (CodeAt.fetch_at placed 0 _ rfl _ (pc.trans (BitVec.add_zero _).symm)).trans rfl

#print axioms combine
#print axioms remove_unit
#print axioms suffix_old
#print axioms suffix_new
#print axioms tail_run
#print axioms restored
#print axioms branch_new
end Alias29.U2752.LogCap.OwnerPass
