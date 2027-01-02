import HT3LaunchReturn2562752

/-! One lazy draw. STEP fixes the drawing child, the slot read on
that child and the exclusive end of the partner list. The saved cursor
can be anywhere in that range, including its end. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

structure Draw where
  j : Nat
  k : Nat
  right : Bool
  seen : Nat
  drawn : Word
  base : Word

namespace Draw
def child (a : Draw) := if a.right then 2*a.j+1 else 2*a.j
def sibling (a : Draw) := if a.right then 2*a.j else 2*a.j+1
def step (a : Draw) := 2*a.k + a.right.toNat
def bit (a : Draw) : Word := if a.right then 1 else 0
def length (a : Draw) := a.k + a.right.toNat
def remaining (a : Draw) := a.length - a.seen
def cursor (a : Draw) := a.base + BitVec.ofNat 64 (32*a.seen)
def partner (a : Draw) (i : Nat) := a.cursor + BitVec.ofNat 64 (32*i)
def left (a : Draw) (i : Nat) := if a.right then a.partner i else a.drawn
def rhs (a : Draw) (i : Nat) := if a.right then a.drawn else a.partner i
def equal (a : Draw) (u : MachineState) (i : Nat) := label u a.drawn = label u (a.partner i)
def missed (a : Draw) (u : MachineState) (i : Nat) := ∀ r < i, ¬ a.equal u r
end Draw

structure Layout (u : MachineState) (a : Draw) : Prop where
  lo : 2 ≤ a.j
  hi : a.j < 412
  mode : u.getReg .x7 = 0
  step : word u (addr a.j) 24 = BitVec.ofNat 64 a.step
  draw : word u (addr a.child) 0 + BitVec.ofNat 64 (32*a.k) = a.drawn
  start : word u (addr a.sibling) 0 = a.base
  valid : slotOK a.drawn
  low : 0xb2010 ≤ a.base.toNat
  align : a.base.toNat % 8 = 0
  high : a.base.toNat + 32*a.length ≤ 0x830000
  count : a.seen ≤ a.length

variable {u : MachineState} {a : Draw} {i : Nat}

theorem Layout.size (l : Layout u a) : a.step+1 < 2^32 := by
  have h := l.high
  unfold Draw.length at h
  unfold Draw.step
  omega

theorem Layout.side (l : Layout u a) : TopSeek.side (BitVec.ofNat 64 a.step) = a.bit := by
  apply BitVec.eq_of_toNat_eq
  have h := l.size
  rw [TopSeek.side,BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change a.step &&& 1 = _
  rw [Nat.and_one_is_mod,Draw.step,Draw.bit]
  cases a.right <;> simp

theorem Layout.offset (l : Layout u a) :
    ((BitVec.ofNat 64 a.step >>> (1 : Nat)) <<< (5 : Nat)) = BitVec.ofNat 64 (32*a.k) := by
  apply BitVec.eq_of_toNat_eq
  have h := l.size
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a.step < 2^64 by omega),Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  have div : a.step / 2 = a.k := by
    unfold Draw.step
    cases a.right <;> simp
    omega
  change a.step / 2 * 32 % 2^64 = _
  rw [div,Nat.mul_comm]

theorem Layout.at_index (l : Layout u a) (hi : i ≤ a.remaining) :
    (a.partner i).toNat = a.base.toNat + 32*(a.seen+i) := by
  have h := l.high
  have count := l.count
  unfold Draw.remaining at hi
  rw [Draw.partner,Draw.cursor,BitVec.add_assoc,← BitVec.ofNat_add,BitVec.toNat_add,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem Layout.cursor_ne (l : Layout u a) : a.cursor ≠ 0 := by
  have h := l.at_index (i := 0) (by omega)
  rw [Draw.partner,Nat.mul_zero,BitVec.add_zero] at h
  have lo := l.low
  intro eq
  rw [eq] at h
  change 0 = _ at h
  omega

theorem Layout.partner (l : Layout u a) (hi : i < a.remaining) : slotOK (a.partner i) := by
  have h := l.high
  have lo := l.low
  have al := l.align
  unfold slotOK
  rw [l.at_index hi.le]
  unfold Draw.remaining at hi
  exact ⟨by omega,by omega,by omega⟩

theorem Layout.last (l : Layout u a) :
    a.partner a.remaining = a.base + BitVec.ofNat 64 (32*a.k) + (a.bit <<< (5 : Nat)) := by
  rw [Draw.partner,Draw.cursor,BitVec.add_assoc,← BitVec.ofNat_add,← Nat.mul_add,
      Draw.remaining,Nat.add_sub_of_le l.count,Draw.length,Nat.mul_add,BitVec.ofNat_add,
      ← BitVec.add_assoc,Draw.bit]
  cases a.right <;> rfl

theorem Layout.frames (l : Layout u a) :
    Span (addr a.j) 64 ∧ Span (addr a.child) 64 ∧ Span (addr a.sibling) 64 := by
  have lo := l.lo
  have hi := l.hi
  have span (k : Nat) (h : 1 ≤ k) (lt : k < 824) : Span (addr k) 64 :=
    ⟨(frame_bounds h lt).1.align,(frame_bounds h lt).1.hi⟩
  unfold Draw.child Draw.sibling
  split <;> exact ⟨span _ (by omega) (by omega),span _ (by omega) (by omega),
    span _ (by omega) (by omega)⟩

#print axioms Layout.size
#print axioms Layout.side
#print axioms Layout.offset
#print axioms Layout.at_index
#print axioms Layout.cursor_ne
#print axioms Layout.partner
#print axioms Layout.last
#print axioms Layout.frames
end Alias29.U2752.HT3.Launch.Group.Lazy
