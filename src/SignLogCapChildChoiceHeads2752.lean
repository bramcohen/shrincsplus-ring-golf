import SignLogCapChildEmptyBanks2752
import SignLogOwnerTreeStart2752
import SignLogCapOwnerStart2752
import SignLogOwnerGate2752
import SignLogStoreSite2752

/-! See docs/reduction/SignLogCapChildChoices2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.ChoiceKeep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Heap (Inventory headPtr)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {s t : MachineState} {p : Word} {i : Nat} {h : Height}


def Above (s t : MachineState) : Prop :=
  ∀ x : Word, 0x800000 ≤ x.toNat → t.getMem x = s.getMem x

theorem Above.trans {v : MachineState} (a : Above s t) (b : Above t v) : Above s v :=
  fun x hx => (b x hx).trans (a x hx)

theorem below {j : Nat} (h : Height) (lo : 2 ≤ i) (cap : (childLayout h).cap i = 12250)
    (hj : j < 64) :
    (LogHeads.slot ((childLayout h).limit i) j).toNat < 0x800000 := by
  have room := (childLayout h).limit_room lo cap
  unfold LogHeads.slot Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.limit
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,cap]
  omega

theorem aboveClear {w : MachineState} (r : Ready h s t) (prior : Prior 128 w t)
    (clear : LogHeads.Cleared (headPtr w 2) (headPtr w 3) 64 w t) : Above w t := by
  have both (i : Nat) (lo : 2 ≤ i) (hi : i < 4) : headPtr w i = (childLayout h).limit i := by
    refine Eq.trans ?_ (r.firstLimit lo hi)
    change (extractWord32 (w.getMem (framePtr i+8)) 0).zeroExtend 64 =
      (extractWord32 (t.getMem (framePtr i+8)) 0).zeroExtend 64
    have eight : (8 : Word).toNat = 8 := rfl
    rw [prior _ (by rw [BitVec.toNat_add_of_lt (by rw [Lazy.frame_nat (by omega)]; omega),
      Lazy.frame_nat (by omega)]; omega)]
  rw [both 2 (by decide) (by decide),both 3 (by decide) (by decide)] at clear

  intro x hx
  apply clear.other
  intro j hj
  have l := below h (i := 2) (by decide) (childCaps (by decide) (by decide)).1 hj
  have rgt := below h (i := 3) (by decide) (childCaps (by decide) (by decide)).1 hj
  constructor <;> intro eq <;> rw [eq] at hx <;> omega

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.ChoiceKeep
