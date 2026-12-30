import SignLogHT3RecordWhole2752
import SignLogHT3RecordOrder2752

/-! See docs/reduction/SignLogHT3RecordPick2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk.Bank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open TopBatch (read w small)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

variable {s t entry : MachineState} {j i k n : Nat}

theorem startAt_eq {r : Reg} (reg : s.getReg r = frame i) :
    (TopSeek.startAt s r).toNat = listStart s i := by
  rw [TopSeek.startAt,reg,TopSeek.first,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
  rfl

theorem complete_eq {r : Reg} (reg : s.getReg r = frame i) (hi : i ≤ 9) :
    (TopSeek.complete s r).toNat = read s (atFrame i+44) := by
  have lt : read s (atFrame i+44) < 2^32 := (s.getWord32 _).isLt
  rw [TopSeek.complete,reg]
  change (TopSeek.word s (w (atFrame i)) 44).toNat = _
  rw [Loop.field _ _ (by unfold atFrame; omega) (by unfold atFrame; omega),
    bv_ofNat_toNat_of_lt (by omega)]

theorem clipped_le (batch : TopSeek.batch s = true) (draw : TopSeek.long s = false) :
    (TopSeek.clipped s).toNat ≤ (TopSeek.complete s .x8).toNat := by
  unfold TopSeek.clipped
  split
  · exact le_rfl
  · rename_i test
    simp [batch,draw,TopSeek.within,BitVec.ult] at test
    omega

theorem Sound.draw (v : Sound entry s j) (lo : j < i) (hi : i ≤ 9)
    (reg : s.getReg .x9 = frame i) (idx : s.getReg .x13 = w k) (lt : k < 2984)
    (draw : TopSeek.long s = false) : InList s i (TopSeek.current s) := by
  have off : (TopSeek.displacement s).toNat = k/2*32 := by
    rw [TopSeek.displacement,idx,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
      small (by omega),Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  have top : listStart s i < 2^32 := (extractWord32 _ _).isLt
  refine v.member (n := k/2) lo hi ?_ ?_
  · rw [TopSeek.current,BitVec.toNat_add,startAt_eq reg,off,Nat.mod_eq_of_lt (by omega),Nat.mul_comm (k/2) 32]
  · simp [TopSeek.long,BitVec.ult] at draw
    rw [← complete_eq reg hi]
    exact draw

theorem Sound.partner (v : Sound entry s j) (lo : j < i) (hi : i ≤ 9)
    (reg : s.getReg .x8 = frame i) (pos : Positioned s j)
    (batch : TopSeek.batch s = true) (draw : TopSeek.long s = false)
    (lt : (s.getReg .x16).toNat + 32*n < (TopSeek.clipped s).toNat) :
    InList s i (TopSeek.slot s n) := by
  obtain ⟨r,eq⟩ := pos.2
  rw [startAt_eq reg] at eq
  have lim := lt.trans_le (clipped_le batch draw)
  rw [complete_eq reg hi] at lim
  have top : read s (atFrame i+44) < 2^32 := (s.getWord32 _).isLt
  have slot : (TopSeek.slot s n).toNat = (s.getReg .x16).toNat + 32*n := by
    rw [TopSeek.slot,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 32*n < 2^64),Nat.mod_eq_of_lt (by omega)]
  exact v.member (n := r+n) lo hi (by omega) (by omega)

theorem Sound.chosen (v : Sound entry s j) (lo : 2 ≤ j) (hi : j ≤ 4)
    (idx : s.getReg .x13 = w k) (lt : k < 2984) (pos : Positioned s j)
    (batch : TopSeek.batch s = true) (draw : TopSeek.long s = false)
    (hit : (s.getReg .x16).toNat + 32*n < (TopSeek.clipped s).toNat)
    (move : ∀ i, 2 ≤ i → i < 824 → ∀ p, InList s i p → InList t i p)
    (left : t.getReg .x17 = if s.getReg .x14 != 0 then TopSeek.slot s n else TopSeek.current s)
    (right : t.getReg .x18 = if s.getReg .x14 != 0 then TopSeek.current s else TopSeek.slot s n) :
    Children t j := by
  unfold Children
  rw [left,right]
  constructor <;> apply move _ (by omega) (by omega)
  all_goals
    rcases pos.1 with ⟨bit,a,b⟩|⟨bit,a,b⟩
    all_goals
      simp only [bit,show ((0 : Word) != 0) = false by decide,
        show ((1 : Word) != 0) = true by decide,if_true,Bool.false_eq_true,if_false]
      first
      | exact v.draw (by omega) (by omega) b idx lt draw
      | exact v.partner (by omega) (by omega) a pos batch draw hit

#print axioms Sound.draw
#print axioms Sound.partner
#print axioms Sound.chosen
end Alias29.U2752.SignerLog.HT3Walk.Bank
