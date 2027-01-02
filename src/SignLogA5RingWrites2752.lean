import SignLogA5RingBounds2752
import Alias29TreeMul

namespace Alias29.U2752.Signer.Scan.RingRows.Twin
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (or57')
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
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
def cell (k : ℕ) := w (8192+32*k)
def capAtCell (k : ℕ) : ℕ := if k = 0 then 135 else 131
def Bounded (k : ℕ) (s : MachineState) := fits s (cell k) (capAtCell k)
def Preserves (s t : MachineState) := ∀ k, k ≤ 46 → Bounded k s → Bounded k t

variable {s t u : MachineState} {j k n : ℕ} {p a : Word}

theorem cellSlot (j : ℕ) : cell (j+1) = slot j := by
  unfold cell slot
  rw [show 8192+32*(j+1) = 8224+32*j by omega]

theorem Preserves.trans (a : Preserves s t) (b : Preserves t u) : Preserves s u :=
  fun k hk old => b k hk (a k hk old)

theorem Preserves.frame (f : ∀ q : Word, 8192 ≤ q.toNat → q.toNat < 9700 →
    t.getMem q = s.getMem q) : Preserves s t := by
  intro k hk old
  have base : 8192 ≤ (cell k).toNat ∧ (cell k).toNat ≤ 9664 := by
    simp only [cell,w,BitVec.toNat_ofNat]
    omega
  unfold Bounded fits
  rw [f (cell k + 16) (by rw [BitVec.toNat_add,show (16 : Word).toNat = 16 by rfl]; omega)
      (by rw [BitVec.toNat_add,show (16 : Word).toNat = 16 by rfl]; omega),
    f (cell k + 8) (by rw [BitVec.toNat_add,show (8 : Word).toNat = 8 by rfl]; omega)
      (by rw [BitVec.toNat_add,show (8 : Word).toNat = 8 by rfl]; omega),
    f (cell k) base.1 (by omega)]
  exact old

private theorem paintedAt (s : MachineState) (p : Word) (x : Word)
    (ne : x ≠ p + 16) (ne' : x ≠ p + 8) (ne'' : x ≠ p + 0) :
    painted s p x = s.getMem x := by rw [painted,if_neg ne,if_neg ne',if_neg ne'']

theorem Marked.bounded (m : Marked s t p a) (dest : p = cell j) (hj : j ≤ 46)
    (valid : s.getReg .x28 = a → Small s (capAtCell j)) :
    Preserves s t ∧ (s.getReg .x28 = a → Bounded j t) := by
  subst p
  have save (hit : s.getReg .x28 = a) : Bounded j t := by
    have small := valid hit
    unfold Bounded fits
    rw [m.memory,m.memory,m.memory,if_pos hit,if_pos hit,if_pos hit]
    simpa [painted,Small] using small
  refine ⟨?_,save⟩
  intro k hk old
  by_cases yes : s.getReg .x28 = a
  · by_cases eq : k = j
    · subst k; exact save yes
    have off (x : Word) (hx : Lane (cell k) x) : t.getMem x = s.getMem x := by
      rw [m.memory,if_pos yes]
      apply paintedAt <;> rcases hx with rfl|rfl|rfl <;> intro e <;>
        have h := congrArg BitVec.toNat e <;>
        simp only [cell,w,BitVec.toNat_add,BitVec.toNat_ofNat,
          show (0 : Word).toNat = 0 by rfl,show (8 : Word).toNat = 8 by rfl,
          show (16 : Word).toNat = 16 by rfl] at h <;> omega
    unfold Bounded fits
    rw [off (cell k+16) (.inr (.inr rfl)),off (cell k+8) (.inr (.inl rfl)),
      off (cell k) (.inl (by simp))]
    exact old
  · unfold Bounded fits
    simp only [m.memory,if_neg yes]
    exact old

theorem Turn.bounded (turn : Turn s t) (b : SerialBound j n s) (hj : j ≤ 45)
    (path : s.getReg .x30 = slot j)
    (skip : j = 45 → n = 34 → s.getReg .x28 ≠ s.getReg .x29) :
    SerialBound j n t ∧ Preserves s t ∧
    (s.getReg .x28 = s.getReg .x29 → Bounded (j+1) t) ∧
    (s.getReg .x28 = s.getReg .x31 → Bounded 0 t) := by
  obtain ⟨u,v,x,y,z,mem⟩ := turn.changes
  obtain ⟨p,save⟩ := x.bounded (path.trans (cellSlot j).symm) (by omega)
    (fun hit => b.sibling (by
      by_cases e : j = 45
      · exact .inr (fun f => skip e f hit)
      · exact .inl e))
  have ub := b.move x.value
  obtain ⟨q,guard⟩ := y.bounded (j := 0) rfl (by decide) (fun _ => ub.guard)
  have last : Preserves v t := .frame (fun a _ _ => congrFun mem a)
  exact ⟨(ub.move y.value).move z,p.trans (q.trans last),
    fun hit => last _ (by omega) (q _ (by omega) (save hit)),
    fun hit => last _ (by decide) (guard (x.serial.trans (hit.trans (x.reg .x31 (by decide)).symm)))⟩
end

#print axioms Turn.bounded
end Alias29.U2752.Signer.Scan.RingRows.Twin
