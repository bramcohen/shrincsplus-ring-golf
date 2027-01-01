import SignLogCapChildNamedHalf2752
import SignLogCapChildNamedRoot2752

/-! See docs/reduction/SignLogCapChildNamedPackets2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel lowBits stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Digest (Place)
open Uniform2754.Calls
open Alias29.U2752.SignerLog
open Signer.MenuChain (Triple)
set_option exponentiation.threshold 600
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {p : Place} {x y : Endpoint} {l r : Triple} {s : MachineState} {g : Hash}

open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed (Selectors)
open TipRead (resultAt)
open PairOrder (coord atPair)
variable {a : Atom → Ans} {h : Height} {bank : Uniform2752.GiveUp.LogRows.Orders.OwnerModel.Inputs}

theorem readTip (ok : Agrees p g a) (hp : (s.getMem 4320).toNat = Keys.pos p)
    (sel : Selectors s) (got : AtLoad h s bank) {o i : Nat}
    (ho : o < h.count) (lt : o < 64) (hi : i < 616) :
    tipValue g s o (selectByte s i 0) (selectByte s i 1) = resultAt a bank o lt i := by
  have bound := PairOrder.livePair (m := 25) (n := i) le_rfl (by omega)
  have left := readHalf ok hp sel got ho (by decide : 0 < 2) bound.1 (2*o) (by omega) (by omega)
  have right := readHalf ok hp sel got ho (by decide : 1 < 2) bound.2 (2*o+1) (by omega) rfl
  rw [sel i hi 0 (by decide),sel i hi 1 (by decide),tipValue,resultAt,ok]
  have eq := queryEq _ _ (rootPacked p (s.getMem 4320) hp ⟨o,lt⟩ left right)
  change _ = labelDec (g _)
  rw [← eq]
  rfl

theorem atTips {Q : Type} [DecidableEq Q] {e : Atom ↪ Q} {z : Q → Ans}
    (ok : Agrees p g (z ∘ e)) (hp : (s.getMem 4320).toNat = Keys.pos p)
    (sel : Selectors s) (got : AtLoad h s bank) :
    FixedTree.Tips h bank e g s z := by
  intro j ho lt xs hit i live
  have view := TipRead.evaluated h bank lt xs hit
  have lim : FixedTree.tips h ≤ 616 := by cases h <;> decide
  exact (readTip ok hp sel got ho lt (by rw [view.size] at live; omega)).trans (view.read i live).symm

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end
