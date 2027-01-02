import SignLogWalkPoolBanks2752
import HT3LoopOutside2752
import TopBatchOutput2752

/-! Every full handler preserves the installed static fields for later
handlers. Tip output lengths come from END versus OUT. Internal batches
use the loaded STOP, including the filter and output cursor. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Signer.Scan.Attached.Route.LowerCall.Batch (InMemory mem_of_halves steps_outside)
open TopBatch (read Valid Items)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {im : Image} {b : Word} {s t : MachineState} {j a n d p m k c : Nat}
  {g : HT3.Loop.Layout} {xs : Items} {cost : ExecCost}

theorem Pool.preserve (pool : Pool s) (hi : j < 824)
    (eq : ∀ z, Valid z → 0x92000 ≤ z → z < 0x9ee00 →
      z ≠ node j+4 → z ≠ node j+44 → z ≠ node j+52 → read t z = read s z) :
    Pool t := by
  intro i il ih
  obtain ⟨first,out,stop⟩ := pool i il ih
  refine ⟨(eq _ ?_ ?_ ?_ ?_ ?_ ?_).trans first,
    (eq _ ?_ ?_ ?_ ?_ ?_ ?_).trans out,(eq _ ?_ ?_ ?_ ?_ ?_ ?_).trans stop⟩
  all_goals unfold node; try unfold Valid
  all_goals omega

theorem Pool.tip (pool : Pool s) (lo : 2 ≤ j) (hi : j < 824)
    (input : TopBatch.Tip s (node j) a n d)
    (done : TopBatch.FinishedTip b s t (node j) a n d) :
    Pool t ∧ BankFrame s t := by
  obtain ⟨first,out,_⟩ := pool j lo hi
  rw [input.first] at first
  rw [input.out] at out
  obtain ⟨left,right⟩ := allocation hi
  have room := input.room
  have endPtr : d + 4*n ≤ 0x4d7210 := by omega
  constructor
  · apply pool.preserve hi
    intro z ok _ top _ x y
    exact done.words z ok x y (.inl (by omega))
  · intro q low _
    exact done.mem q (.inr (by unfold node; omega)) (.inr (by omega))

theorem Pool.batch (pool : Pool s) (lo : 2 ≤ j) (hi : j < 824)
    (site : g.f = node j) (input : HT3.Loop.Input g p m s)
    (done : HT3.Loop.Batch im b g p m s t xs cost) :
    Pool t ∧ BankFrame s t := by
  obtain ⟨first,_,stop⟩ := pool j lo hi
  rw [← site,input.start] at first
  rw [← site,input.stop] at stop
  obtain ⟨left,right⟩ := allocation hi
  have endPtr : g.d + 4*g.cap ≤ 0x4d7210 := by omega
  constructor
  · apply pool.preserve hi
    intro z ok low top x y w
    exact done.unchanged z ok (.inr (by omega)) (by rw [site]; exact x)
      (by rw [site]; exact y) (by rw [site]; exact w) (.inl (by omega))
  · intro q low _
    exact done.memory input.toBounds q (.inr (by omega))
      (.inr (by rw [site]; unfold node; omega)) (.inr (by omega))

/-- The short internal return writes only COMPLETE, USED and a possible
single pointer. The instruction path also covers unaligned memory keys. -/
theorem Pool.short (pool : Pool s) (lo : 2 ≤ j) (hi : j < 824)
    (input : TopBatch.Internal s (node j) a n d)
    (run : Steps im s k c t)
    (done : TopBatch.Returned b s t (node j) a n d xs) :
    Pool t ∧ BankFrame s t := by
  have out := (pool j lo hi).2.1
  rw [input.out] at out
  obtain ⟨left,right⟩ := allocation hi
  have lim : node j + 56 ≤ 0x9ee00 := by unfold node; omega
  constructor
  · apply pool.preserve hi
    intro z ok _ top _ x y
    exact done.words z ok x y (by omega)
  · intro q low _
    by_cases valid : InMemory q
    · obtain ⟨align,bound⟩ := valid
      refine mem_of_halves ⟨align,bound⟩ ?_ ?_
      all_goals exact done.words _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega)
    · exact steps_outside run valid

#print axioms Pool.preserve
#print axioms Pool.tip
#print axioms Pool.batch
#print axioms Pool.short
end Alias29.U2752.SignerLog.HT3Walk
