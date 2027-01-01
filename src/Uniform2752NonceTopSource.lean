import Uniform2752NonceTopReturn
import SignLogRetainedWalk2752

/-! See ReaderTopSource2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch)
open Signer.SaveTop (source)
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000

theorem selectedData {x : Paid} {d w : MachineState} {a : Tree × Tree}
    (launch : Launch x d w)
    (got : evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a) :
    ∃ t, atPair t a ∧ Signer.Scan.SavedPath.Data t d := by
  obtain ⟨t,returned,pair⟩ := selectedTop x got
  exact ⟨t,pair,SignerLog.HT3Walk.sameCopy returned.boot.1.path x.returned.boot.1.path
    (launch.hit.saved x.scan.carry.path)⟩

theorem commonSource {s t : MachineState} {a : Tree × Tree}
    (left : atPair s a) (right : atPair t a)
    (i : ℕ) (lo : 2 ≤ i) (hi : i < 824) :
    ∃ b, atTree s i (source s i) b ∧ atTree t i (source t i) b := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < 4
    · rcases show i = 2 ∨ i = 3 by omega with rfl|rfl
      · have root (u : MachineState) : source u 2 = u.getReg .x17 := by rw [source]; rfl
        rw [root,root]
        exact ⟨a.1,left.1,right.1⟩
      · have root (u : MachineState) : source u 3 = u.getReg .x18 := by rw [source]; rfl
        rw [root,root]
        exact ⟨a.2,left.2,right.2⟩
    obtain ⟨b,x,y⟩ := ih (i/2) (by omega) (by omega) (by omega)
    cases b with
    | low v k n =>
      rw [atTree] at x
      have := x.2.1
      omega
    | up v k l r =>
      rw [atTree] at x y
      obtain ⟨_,_,_,_,_,xl,xr⟩ := x
      obtain ⟨_,_,_,_,_,yl,yr⟩ := y
      have child (u : MachineState) : source u i =
          Signer.SaveTop.ptr (u.getMem (source u (i/2) + 16)) (i%2) := by
        rw [source,if_neg small]
      rw [child s,child t]
      rcases show i%2 = 0 ∨ i%2 = 1 by omega with even|odd
      · rw [even]
        have eq : 2*(i/2) = i := by omega
        rw [eq] at xl yl
        exact ⟨l,xl,yl⟩
      · rw [odd]
        have eq : 2*(i/2)+1 = i := by omega
        rw [eq] at xr yr
        exact ⟨r,xr,yr⟩

#print axioms selectedData
#print axioms commonSource
end Alias29.U2752.Top.Mem.SignerHeap
