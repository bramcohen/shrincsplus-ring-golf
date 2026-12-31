import ReaderPhysicalUnique2752
import SignHT0Return

/-! ReaderPhysicalExit2752 and NonceMixedExit2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.OwnerPath (Height resume entry)
open Issue (Prefix Endpoint observe ownerStop)
open Issue.Opening
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

def TreeExit (s : MachineState) : Prop :=
  (∃ l : Height, s.pc = resume l) ∧ (s.getReg .x10 = 0 ∨ s.getReg .x10 = 1)

private def After (s : MachineState) :=
  Next s ∨ s.pc = 0x74ac ∨ s.pc = 0x74b0 ∨ s.pc = 0x74b4 ∨ s.pc = 0x74b8 ∨
    (s.pc = 0x74bc ∧ s.getReg .x5 = 1)

variable {s t : MachineState} {g : Hash}

open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (Back)

theorem backPC {l : Tree} {bit : Word} (ret : Back l t bit) :
    ∃ h : Height, t.pc = resume h := by
  cases l with
  | four => exact ⟨.h4,ret.1⟩
  | five => exact ⟨.h5,ret.1⟩
  | six => exact ⟨.h6,ret.1⟩

theorem typedPC (typed : Typed t) :
    (∃ h : Height, t.pc = resume h) ∧ t.getReg .x10 = 1 := by
  obtain ⟨k,_,_,_,_,_,ret,_⟩ := typed
  exact ⟨⟨k,ret.pc⟩,ret.ok⟩

#print axioms backPC
#print axioms typedPC

private theorem afterStep (ok : After s) :
    Canon.Stuck image ownerStop s ∨
    ∃ t, Prefix image g ownerStop s t 1 ∧ After t := by
  rcases ok with (here|safe|reject)|test|jump|clear|mode|⟨halt,one⟩
  · rcases Canon.cases_of (im := image) (cut := ownerStop) s with st|⟨_,op,_⟩|⟨i,t,go,op,step⟩
    · exact .inl st
    · exact ((Issue.Opening.control log_layout.opening log_layout.opening here op).2.1 rfl).elim
    · exact .inr ⟨t,Prefix.ordinary go op step,
        .inl ((Issue.Opening.control log_layout.opening log_layout.opening here op).2.2 t step)⟩
  · rcases Canon.cases_of (im := image) (cut := ownerStop) s with st|⟨_,op,_⟩|⟨i,t,go,op,step⟩
    · exact .inl st
    · exact ((Issue.Pack.control Issue.Pack.strip_here safe op).2.1 rfl).elim
    · refine .inr ⟨t,Prefix.ordinary go op step,?_⟩
      rcases (Issue.Pack.control Issue.Pack.strip_here safe op).2.2 t step with safe'|pc
      · exact .inl (.inr (.inl safe'))
      · exact .inr (.inl pc)
  · exact .inl (.inl (.inr reject))
  · refine .inr ⟨_,checked_on tail_code test,?_⟩
    split
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inl rfl))
  · have op : fetch image s = some (.base (.JAL .x0 (BitVec.ofInt 21 (-24900)))) :=
      (CodeAt.fetch_at tail_code 1 _ rfl s jump).trans rfl
    refine .inr ⟨s.setPC 0x136c,Prefix.ordinary (by unfold ownerStop; rw [jump]; decide) op ?_,
      .inl (.inr (.inr rfl))⟩
    change some (s.setPC (s.pc + signExtend21 (BitVec.ofInt 21 (-24900)))) = _
    rw [jump] <;> rfl
  · have op : fetch image s = some (.base (.ADDI .x10 .x0 0)) :=
      (CodeAt.fetch_at tail_code 2 _ rfl s clear).trans rfl
    refine .inr ⟨(s.setReg .x10 0).setPC 0x74b8,
      Prefix.ordinary (by unfold ownerStop; rw [clear]; decide) op ?_,
      .inr (.inr (.inr (.inr (.inl rfl))))⟩
    change some ((s.setReg .x10 0).setPC (s.pc+4)) = _
    rw [clear] <;> rfl
  · have op : fetch image s = some (.base (.ADDI .x5 .x0 1)) :=
      (CodeAt.fetch_at tail_code 3 _ rfl s mode).trans rfl
    refine .inr ⟨(s.setReg .x5 1).setPC 0x74bc,
      Prefix.ordinary (by unfold ownerStop; rw [mode]; decide) op ?_,
      .inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))⟩
    change some ((s.setReg .x5 1).setPC (s.pc+4)) = _
    rw [mode] <;> rfl
  · have op : fetch image s = some (.base .ECALL) :=
      (CodeAt.fetch_at tail_code 4 _ rfl s halt).trans rfl
    exact .inl (.inr (.inr (.inl ⟨op,fun h => absurd (one.symm.trans h.1) (by decide)⟩)))

private theorem afterObserve (ok : After s) (k : ℕ) :
    After (observe image g ownerStop k s).1 := by
  induction k generalizing s with
  | zero => exact ok
  | succ k ih =>
    rcases afterStep (g := g) ok with st|⟨t,path,next⟩
    · change After (Canon.E image ownerStop g s (k+1))
      rw [Canon.stuck_end st]
      exact ok
    · rw [path k]
      exact ih next

theorem noLaterExit (g : Hash) (s : MachineState) (out : TreeExit s)
    (k : ℕ) (pos : 0 < k) : ¬ TreeExit (observe image g ownerStop k s).1 := by
  obtain ⟨⟨l,pc⟩,zero|one⟩ := out
  · have run := dryMiss miss_code branch_code l s g pc zero
    rintro ⟨⟨j,eq⟩,_⟩
    by_cases low : k ≤ 4
    · exact run.away k pos low j eq
    · have done : Endpoint image ownerStop (missed s) := .inl (.inl rfl)
      rw [run.run.1.finish done (by omega : 4 ≤ k)] at eq
      change (0x8ce8 : Word) = resume j at eq
      cases j <;> exact absurd eq (by decide)
  · have run := dryDispatch branch_code l s g pc one
    rintro ⟨⟨j,eq⟩,_⟩
    by_cases low : k ≤ 3
    · exact run.away k pos low j eq
    · have here : After (dispatched l s) := by
        refine .inl (.inl (.inl ?_))
        change pathPC (entry l) = true
        cases l <;> decide
      have next : After (observe image g ownerStop k s).1 := by
        rw [show k = k-3+3 by omega,run.run.1 (k-3)]
        exact afterObserve here _
      rcases next with ok|a|a|a|a|⟨a,_⟩
      · exact nextAvoid ok j eq
      all_goals rw [eq] at a; cases j <;> exact absurd a (by decide)

variable {i j : MachineState} {n m : ℕ}

private theorem exitBound (l : Prefix image g ownerStop s i n)
    (r : Prefix image g ownerStop s j m) (ti : TreeExit i) (tj : TreeExit j) : m ≤ n := by
  by_contra bad
  have eq := ownerAt r
  rw [show m = m-n+n by omega,l (m-n)] at eq
  have later : (observe image g ownerStop (m-n) i).1 = j := eq
  exact noLaterExit g i ti (m-n) (by omega) (later.symm ▸ tj)

theorem exitUnique (l : Prefix image g ownerStop s i n)
    (r : Prefix image g ownerStop s j m) (ti : TreeExit i) (tj : TreeExit j) : i = j ∧ n = m := by
  have eq := Nat.le_antisymm (exitBound r l tj ti) (exitBound l r ti tj)
  subst m
  exact ⟨(ownerAt l).symm.trans (ownerAt r),rfl⟩

#print axioms afterStep
#print axioms afterObserve
#print axioms noLaterExit
#print axioms exitBound
#print axioms exitUnique
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
