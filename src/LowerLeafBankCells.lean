import LowerLeafVisit
import SignLogScanBanks2752

/-! Retain every saved value of the selected chain, including its un-hashed final store. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base (nat_lor_eq_add_of_shift)
open Signer.Scan
open Signer.Scan.Attached (Layer)
open LeafMark (endpointAddr endpoint_nat)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {l : Layer} {s t u : MachineState} {h : Hash} {d k i j : ℕ} {flag : Word}

def SmallAcc (s : MachineState) : Prop :=
  LeafPoly.value (LeafPoly.acc s) < 2^121 * 131

def SmallCell (l : Layer) (s : MachineState) (i : ℕ) : Prop :=
  (OwnerCodec.bytes (Reveal.lowerValue s (markAddr l i))).toNat < 2^121 * 131

theorem Turn.small (r : Turn l h flag d k s t) : SmallAcc t := by
  obtain ⟨a,live⟩ := r.live
  unfold LeafMark.live at live
  have val := live.value
  have low := (a.extractLsb' 0 121).isLt
  have rem := Nat.mod_lt (a.extractLsb' 128 64).toNat (by decide : 0 < 131)
  have small : (FoldRound.result a).toNat < 2^121 * 131 := by
    rw [FoldRound.result, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  rw [val] at small
  dsimp only [SmallAcc, LeafPoly.value, LeafPoly.acc]
  omega

theorem SmallAcc.saved (a : SmallAcc s)
    (lo : t.getMem (markAddr l i) = s.getReg .x13)
    (mid : t.getMem (markAddr l i + 8) = s.getReg .x14)
    (hi : t.getMem (markAddr l i + 16) = s.getReg .x15) : SmallCell l t i := by
  unfold SmallCell Reveal.lowerValue
  rw [lo,mid,hi]
  unfold OwnerCodec.bytes
  rw [BitVec.toNat_append,Nat.or_comm,
    nat_lor_eq_add_of_shift ((s.getReg .x14) ++ (s.getReg .x13)).isLt,
    BitVec.toNat_append,Nat.or_comm,nat_lor_eq_add_of_shift (s.getReg .x13).isLt]
  dsimp only [SmallAcc, LeafPoly.value, LeafPoly.acc] at a ⊢
  omega

theorem SmallCell.move (a : SmallCell l s i)
    (keep : ∀ p : Word, p.toNat ≤ 16 →
      t.getMem (markAddr l i + p) = s.getMem (markAddr l i + p)) : SmallCell l t i := by
  have zero := keep 0 (by decide)
  rw [add_zero] at zero
  unfold SmallCell Reveal.lowerValue
  rw [zero,keep 8 (by decide),keep 16 (by decide)]
  exact a

theorem earlierMark (l : Layer) (hi : i < 1134) (before : i < j)
    (p : Word) (hp : p.toNat ≤ 16) : unaffected l 0 j (markAddr l i + p) := by
  have := buf_range l
  unfold unaffected awayPacket
  rw [mark_nat l hi p hp]
  omega

theorem ViaMarks.small (q : ViaMarks l h 0 d k s t) (hd : d < chains l)
    (a : SmallAcc s) : SmallAcc t ∧
      ∀ r, k ≤ r → r < rounds l → SmallCell l t (slot l d r) := by
  induction q with
  | endAt => exact ⟨a,fun _ lo hi => (Nat.not_lt.mpr lo hi).elim⟩
  | @next k s v t _ hk turn rest ih =>
    obtain ⟨last,cells⟩ := ih turn.small
    refine ⟨last,?_⟩
    intro r lo hi
    by_cases eq : r = k
    · subst r
      obtain ⟨x,y,z⟩ := turn.saved rfl
      apply (a.saved x y z).move
      intro p hp
      exact rest.frame _ (earlierMark l (slot_lt hd hk.le) (by unfold slot; omega) p hp)
    · exact cells r (by omega) hi

theorem Endpoint.bank (e : Endpoint l s t d) (hd : d < chains l)
    (p : Word) (hp : 0x800000 ≤ p.toNat) : t.getMem p = s.getMem p := by
  have small := lt_of_lt_of_le hd (max_chains l)
  have a := endpoint_nat small
  have add (k : Word) (hk : k.toNat ≤ 16) : (endpointAddr d+k).toNat = 0x6000+24*d+k.toNat := by
    rw [BitVec.toNat_add,a,Nat.mod_eq_of_lt (by omega)]
  have b : (endpointAddr d+8).toNat = 0x6000+24*d+8 := add _ (by decide)
  have c : (endpointAddr d+16).toNat = 0x6000+24*d+16 := add _ (by decide)
  apply e.frame <;> apply ne_of_apply_ne BitVec.toNat <;> omega

theorem Body.small (q : Body l h 0 d s t) (hd : d < chains l) (a : SmallAcc s)
    (hk : k ≤ rounds l) : SmallCell l t (slot l d k) := by
  obtain ⟨u,v,path,_,effect,_,out⟩ := q.path
  obtain ⟨last,cells⟩ := path.small hd a
  have atV : SmallCell l v (slot l d k) := by
    rcases Nat.eq_or_lt_of_le hk with eq|lt
    · subst k
      obtain ⟨x,y,z⟩ := effect.value rfl
      exact last.saved x y z
    · apply (cells k (Nat.zero_le _) lt).move
      intro p hp
      apply effect.frame
      intro _
      rw [mark_nat l (slot_lt hd lt.le) p hp]
      unfold slot
      omega
  apply atV.move
  intro p hp
  apply out.bank hd
  rw [mark_nat l (slot_lt hd hk) p hp]
  have := buf_range l
  omega

#print axioms Turn.small
#print axioms SmallAcc.saved
#print axioms SmallCell.move
#print axioms earlierMark
#print axioms ViaMarks.small
#print axioms Endpoint.bank
#print axioms Body.small
end Alias29.U2752.LowerLeaf
