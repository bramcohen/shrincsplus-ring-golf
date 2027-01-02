import SignLogA5TopEntry2752
import SignLogA5Launch2752

/-! The isolated and physical top walks read the same sibling.
See SignLogA5TopTarget2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem Paid.hasCounts (x : Paid) : LogCap.HasCounts x.v := by
  obtain ⟨frame,room,_,_⟩ := x.returned.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  have start := LogCap.startup_eq_first frame.pc limit frame.state frame.counter frame.paid
  unfold Paid.v
  rw [start]
  apply allCounts.preserve frame.counts
  intro q hq
  have := hq.bounds
  exact LogCap.first_mem _ q (by omega)

theorem savedLabel {tree s t : MachineState} (left : SavedPath.Data tree s)
    (right : SavedPath.Data tree t) {r : ℕ} (hr : r < 412) :
    HT3.label s r = HT3.label t r := by
  obtain ⟨lo,hi⟩ := HT3.sibling_bounds hr (Nat.zero_le _)
  have a := left.saved _ lo hi
  have b := right.saved _ lo hi
  let q := Signer.SaveTop.slot (HT3.sibling r 0)
  change HT3.value (s.getMem q) (s.getMem (q+8)) =
    HT3.value (t.getMem q) (t.getMem (q+8))
  unfold q
  rw [a.low,a.high,b.low,b.high]

theorem Entry.topTarget {x : Paid} {s t d w u : MachineState} {y : ℕ} {p : Place}
    (entry : Entry x d w .ht2 y u s) (launch : Launch x d w)
    (which : p = baseAt x.p .ht2 ∨ p = chosenAt x.p .ht2)
    (out : HT3.Output p.2.2.2.val (start x.v p y .ht2) t) :
    t.getMem 0x18f0 = s.getMem 0x18f0 := by
  have atTop : s = w := entry.prior
  have row : p.2.2.2.val = x.p.2.2.2.val := by rcases which with rfl|rfl <;> rfl
  have physical := launch.hit.saved x.scan.carry.path
  have label := savedLabel (x.topData p y) physical x.p.2.2.2.isLt
  rw [atTop,out.target,launch.top.target,row,label]

#print axioms Paid.hasCounts
#print axioms savedLabel
#print axioms Entry.topTarget
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
