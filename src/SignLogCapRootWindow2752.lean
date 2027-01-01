import SignLogCapFreshDraw2752
import SignLogCapPick2752

/-! See docs/reduction/SignLogCapRootWindow2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open FreshDraw (CapSeekWindow RootFresh RootLayout drawChild peerChild)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

theorem rootWindow (z : Site) : CapSeekWindow image z.seek := by
  constructor <;> cases z with
  | lower l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  | owner l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem rootLimit (z : Site) : z.seek.toNat + 4*18 < 2^64 := by
  cases z with
  | lower l => cases l <;> decide
  | owner l => cases l <;> decide

theorem rootFree (z : Site) (u : MachineState) (lo : z.seek.toNat ≤ u.pc.toNat)
    (hi : u.pc.toNat < z.seek.toNat + 4*18) : ¬ z.cut u := by
  have band := And.intro lo hi
  cases z with
  | lower l => rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  | owner l => rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)

theorem Pick.rootFresh {z : Site} {s : MachineState} {b : Bool} {j : Nat}
    (a : Pick z s b j) (small : j < 12250) : RootFresh s z.rootAddr (ordinal b j) := by
  have layout : RootLayout z.rootAddr := by
    cases z with
    | lower _ => exact FreshDraw.lower_root_valid
    | owner _ => exact FreshDraw.owner_root_valid
  have bound : ordinal b j < 2^32 := by
    cases b <;> simp only [ordinal,Bool.false_eq_true,if_false,if_true] <;> omega
  have left := a.left
  have index := a.step
  have clear := a.clear
  unfold TopSeek.field at left index clear
  rw [a.root] at left index clear
  exact ⟨⟨layout,bound,a.ref.symm.trans a.root,a.mode,left,index⟩,a.root,clear⟩

theorem ordinalFrames (z : Site) (b : Bool) (j : Nat) :
    drawChild z.rootAddr (ordinal b j) = z.childFrame b ∧
    peerChild z.rootAddr (ordinal b j) = z.childFrame (!b) := by
  have parity : ordinal b j % 2 = if b then 0 else 1 := by
    cases b <;> simp only [ordinal,Bool.false_eq_true,if_false,if_true] <;> omega
  rw [drawChild,peerChild,parity]
  cases z <;> cases b <;> exact ⟨rfl,rfl⟩

end Alias29.U2752.LogHeads.Bucket.Site
