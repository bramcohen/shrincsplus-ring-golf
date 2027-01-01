import SignLogA5Packed2752
import SignLogTraceReplay2752

/-! ReaderPhysicalUnique2752.md. The typed owner return occurs only once. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Issue (Prefix TracePrefix ownerStop observe replay_glue)
open Issue.Opening (Typed)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {h g : Hash} {s i j : MachineState} {n m : ℕ} {xs ys : List Query}

theorem ownerAt (path : Prefix image h ownerStop s i n) :
    (observe image h ownerStop n s).1 = i := by
  have eq := congrArg Prod.fst (path 0)
  rw [Nat.zero_add] at eq
  exact eq

theorem typedBound (l : Prefix image h ownerStop s i n) (r : Prefix image h ownerStop s j m)
    (ti : Typed i) (tj : Typed j) : m ≤ n := by
  by_contra bad
  have eq := ownerAt r
  rw [show m = m-n+n by omega,l (m-n)] at eq
  have later : (observe image h ownerStop (m-n) i).1 = j := eq
  exact noLaterTyped h ti (m-n) (by omega) (later.symm ▸ tj)

theorem typedUnique (l : Prefix image h ownerStop s i n) (r : Prefix image h ownerStop s j m)
    (ti : Typed i) (tj : Typed j) : i = j ∧ n = m := by
  have eq := Nat.le_antisymm (typedBound r l tj ti) (typedBound l r ti tj)
  subst m
  exact ⟨(ownerAt l).symm.trans (ownerAt r),rfl⟩

theorem typedOnCommon (l : Prefix image h ownerStop s i n) (r : Prefix image g ownerStop s j m)
    (u : TracePrefix h ownerStop s i n xs) (v : TracePrefix g ownerStop s j m ys)
    (ti : Typed i) (tj : Typed j) (eq : ∀ q ∈ xs, q ∈ ys → h q = g q) :
    i = j ∧ n = m := by
  obtain ⟨⟨left,_⟩,⟨right,_⟩⟩ := replay_glue l u r v eq
  exact typedUnique left right ti tj

#print axioms ownerAt
#print axioms typedBound
#print axioms typedUnique
#print axioms typedOnCommon
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
