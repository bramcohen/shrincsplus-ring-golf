import SignLogA5RingBounds2752
import Alias29TreeMul

/-! Numeric effect of the three answer readers. See SignLogA5RingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (or57')
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

def Small (s : MachineState) (r : ℕ) :=
  (s.getReg .x15 ++ (s.getReg .x14 ++ s.getReg .x13)).toNat < 2^121*r

private theorem limbs (lo m hi : Word) :
    (hi ++ (m ++ lo)).toNat = hi.toNat * 2^128 + (m.toNat * 2^64 + lo.toNat) := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (m ++ lo).isLt,
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt lo.isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq]

private theorem reduced (lo m hi r : Word) (pos : r ≠ 0) :
    let d := rv64_remu hi r
    ((d >>> (7:Nat)) ++ ((((m <<< (7:Nat)) >>> (7:Nat)) ||| (d <<< (57:Nat))) ++ lo)).toNat <
      2^121 * r.toNat := by
  dsimp only
  have small : ((m <<< (7:Nat)) >>> (7:Nat)).toNat < 2^57 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := (m <<< (7:Nat)).isLt
    omega
  have lim : (rv64_remu hi r).toNat < r.toNat := by
    rw [rv64_remu_toNat hi r pos]
    apply Nat.mod_lt
    by_contra bad
    exact pos (BitVec.eq_of_toNat_eq (by change r.toNat = 0; omega))
  have := lo.isLt
  rw [limbs,or57' _ _ small,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  omega

variable {s t : MachineState} {j n r : ℕ}

theorem Small.move (small : Small s r) (v : Value s t) : Small t r := by
  unfold Small
  rw [v.high,v.mid,v.low]
  exact small

theorem Small.weaken (small : Small s 131) : Small s 135 :=
  lt_trans small (by decide : 2^121 * 131 < 2^121 * (135:ℕ))

structure SerialBound (j n : ℕ) (s : MachineState) : Prop where
  radix : s.getReg .x3 = 131 ∨ (j = 45 ∧ n = 35 ∧ s.getReg .x3 = 135)
  guard : Small s 135
  sibling : j ≠ 45 ∨ n ≠ 34 → Small s 131

theorem SerialBound.move (b : SerialBound j n s) (v : Value s t) : SerialBound j n t :=
  ⟨by rw [v.radix]; exact b.radix,b.guard.move v,fun h => (b.sibling h).move v⟩

theorem SerialBound.last (b : SerialBound j 0 s) : s.getReg .x3 = 131 :=
  b.radix.resolve_right (fun h => absurd h.2.1 (by decide))

theorem seedBound (s : MachineState) : SerialBound 45 35 (readSeed.res.toState s) := by
  have a : Small (readSeed.res.toState s) 131 := by
    unfold Small
    rw [limbs,show (readSeed.res.toState s).getReg .x15 = 0 from rfl,show (0 : Word).toNat = 0 by rfl]
    have m := ((readSeed.res.toState s).getReg .x14).isLt
    have l := ((readSeed.res.toState s).getReg .x13).isLt
    omega
  exact ⟨.inr ⟨rfl,rfl,rfl⟩,a.weaken,fun _ => a⟩

private theorem pairSmall (s : MachineState) (rad : s.getReg .x3 ≠ 0) :
    Small (readPair.res.toState s) (s.getReg .x3).toNat := by
  simp only [Small,Result.toState_getReg,readPair.res,RegFile.get,E.eval,BinOp.eval]
  exact reduced _ _ _ _ rad

private theorem linkSmall (s : MachineState) (rad : s.getReg .x3 ≠ 0) :
    Small (readLink.res.toState s) (s.getReg .x3).toNat := by
  simp only [Small,Result.toState_getReg,readLink.res,RegFile.get,E.eval,BinOp.eval]
  exact reduced _ _ _ _ rad

theorem pairBound (j n : ℕ) (rad : s.getReg .x3 = 131) :
    SerialBound j n (readPair.res.toState s) := by
  have a := pairSmall s (by rw [rad]; decide)
  rw [rad] at a
  exact ⟨.inl rad,Small.weaken a,fun _ => a⟩

theorem SerialBound.link (b : SerialBound j (n+1) s) (h : Hash) :
    SerialBound j n (readLink.res.toState (answer h (link.res.toState s))) := by
  let q := answer h (link.res.toState s)
  have same : q.getReg .x3 = s.getReg .x3 := rfl
  rcases b.radix with rad|⟨rfl,num,rad⟩
  · have a := linkSmall q (by rw [same,rad]; decide)
    rw [same,rad] at a
    exact ⟨.inl rfl,Small.weaken a,fun _ => a⟩
  · have a := linkSmall q (by rw [same,rad]; decide)
    rw [same,rad] at a
    exact ⟨.inl rfl,a,fun bad => False.elim (by omega)⟩

#print axioms Small.move
#print axioms Small.weaken
#print axioms SerialBound.move
#print axioms SerialBound.last
#print axioms seedBound
#print axioms pairBound
#print axioms SerialBound.link
end Alias29.U2752.Signer.Scan.RingRows.Twin
