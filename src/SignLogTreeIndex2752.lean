import SignLogResumeFrame2752
import SignMenuRoute2752

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route (Request Fields shift)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1300000

def CommonTree (p q : Place) : Layer → Prop
  | .ht2 => p.2.2.2 = q.2.2.2
  | .ht1 => p.2.2 = q.2.2
  | .ht0 => p.2 = q.2

theorem CommonTree.index {p q : Place} {l : Layer} (same : CommonTree p q l) :
    Keys.pos p >>> shift l = Keys.pos q >>> shift l := by
  have := p.1.isLt
  have := p.2.1.isLt
  have := p.2.2.1.isLt
  have := q.1.isLt
  have := q.2.1.isLt
  have := q.2.2.1.isLt
  cases l <;> simp only [CommonTree] at same <;>
    simp only [Keys.pos,shift,Nat.shiftRight_eq_div_pow,same] <;> omega

theorem request_index {p q : Place} {l : Layer} {s t u v w z : MachineState}
    {A B : Word → Prop} {n k m j : ℕ} (same : CommonTree p q l)
    (x : Request A u v p n k l s) (y : Request B w z q m j l t) :
    s.getReg .x11 = t.getReg .x11 := by
  rw [x.treeIndex,y.treeIndex,x.fields 4320 (by unfold Fields; decide),
    y.fields 4320 (by unfold Fields; decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,packed_pos x.coords,packed_pos y.coords]
  exact same.index

end Alias29.U2752.SignerLog.Scan
