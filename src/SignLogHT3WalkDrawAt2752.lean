import SignLogHT3WalkTipEvent2752
import SignLogHT3WalkDraw2752

/-!
One lazy draw at a join, in list indices (docs/reduction/HT3FirstPassWalk2752.md, events 4-6).

* `AtRange r s j x p` : at `loc 24` the frame is `j`, the drawn and partner frames are the two
  children of `j` for STEP `x`, and the partner cursor is index `p` of the partner list.
* `draw_at` : the draw reads record `x/2` of the drawn list and scans partners `p ..< owed x`.
  It exhausts at `loc 51` in `11 + 4 (owed x - p)` steps, or reaches `loc 43` at partner
  `p + i` in `10 + 4 (i+1)` steps with the cursor at index `p + i + 1`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc label Span Kept)

variable {im : Image} {b : Word} {r s : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j x p : Nat}

structure AtRange (r s : MachineState) (j x p : Nat) : Prop where
  ptr : s.getReg .x4 = frame j
  drawn : s.getReg .x9 = frame (drawChild j x)
  partner : s.getReg .x8 = frame (otherChild j x)
  step : s.getReg .x13 = BitVec.ofNat 64 x
  side : (s.getReg .x14).toNat = x % 2
  cursor : (s.getReg .x16).toNat = listStart r (otherChild j x) + 32 * p

theorem disp_nat (y : Word) (hx : y.toNat < 2^32) :
    ((y >>> (1 : Nat)) <<< (5 : Nat)).toNat = 32 * (y.toNat / 2) := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem side_nat (y : Word) (hy : y.toNat < 2) : (y <<< (5 : Nat)).toNat = 32 * y.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

theorem startAt_nat (heap : Heap r s c st cur) {reg : Reg} {k : Nat} (h : s.getReg reg = frame k)
    (lo : 1 ≤ k) (hk : k < 824) : (TopSeek.startAt s reg).toNat = listStart r k := by
  rw [TopSeek.startAt, TopSeek.first, h, toNat_zext32, ← heap.start k lo hk]; rfl

theorem frame_span {k : Nat} (hk : k < 824) : Span (frame k) 64 := by
  unfold Span; rw [frame_nat (by omega)]; unfold MEMORY_BYTES; omega

/-- The equality survives advancement of the cursor. See SignLogRetainedEvents2752.md. -/
def AgreeAt (u : MachineState) : Prop :=
  label u (u.getReg .x16 - 32) = label u (u.getReg .x20)

theorem agreeAt_of_scan {u : MachineState} {i : Nat} (keep : Kept s u)
    (x20 : u.getReg .x20 = TopSeek.current s)
    (x16 : u.getReg .x16 = s.getReg .x16 + BitVec.ofNat 64 (32*(i+1)))
    (same : label s (s.getReg .x16 + BitVec.ofNat 64 (32*i)) = label s (TopSeek.current s)) :
    AgreeAt u := by
  have prev : u.getReg .x16 - 32 = s.getReg .x16 + BitVec.ofNat 64 (32*i) := by
    rw [x16,Nat.mul_succ,BitVec.ofNat_add,← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  rw [AgreeAt,prev,x20]
  simpa only [label,TopSeek.word,MachineState.getMem,keep.mem] using same

#print axioms agreeAt_of_scan

theorem draw_at (code : CodeAt im b TopSeek.code) (heap : Heap r s c st cur) (shape : Shape r M)
    (pc : s.pc = loc b 24) (mode : s.getReg .x7 = 0) (at24 : AtRange r s j x p)
    (lo : 1 ≤ j) (hj : j < 412) (hd : x / 2 < c (drawChild j x))
    (ho : owed x ≤ c (otherChild j x)) (hp : p ≤ owed x) (small : x < 2^32) :
    ∃ t n, Steps im s n n t ∧ Kept s t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x13 = s.getReg .x13 ∧ t.getReg .x14 = s.getReg .x14 ∧
      t.getReg .x20 = TopSeek.current s ∧
      (TopSeek.current s).toNat = listStart r (drawChild j x) + 32 * (x / 2) ∧
      ((t.pc = loc b 51 ∧ n = 11 + 4 * (owed x - p)) ∨
        (t.pc = loc b 43 ∧ ∃ i, p + i < owed x ∧ n = 10 + 4 * (i + 1) ∧
          (t.getReg .x16).toNat = listStart r (otherChild j x) + 32 * (p + i + 1) ∧
          AgreeAt t ∧ label s (s.getReg .x16 + BitVec.ofNat 64 (32*i)) = label s (TopSeek.current s) ∧
          ∀ i', i' < i →
            label s (s.getReg .x16 + BitVec.ofNat 64 (32*i')) ≠ label s (TopSeek.current s))) := by
  have d2 : 2 ≤ drawChild j x := by unfold drawChild; omega
  have d3 : drawChild j x < 824 := by unfold drawChild; omega
  have o2 : 2 ≤ otherChild j x := by unfold otherChild; omega
  have o3 : otherChild j x < 824 := by unfold otherChild; omega
  have dlo := shape.listLo _ d2 d3
  have dal := shape.listAlign _ d2 d3
  have dtop := shape.listTop _ d2 d3
  have dcap := heap.bound _ d2 d3
  have olo := shape.listLo _ o2 o3
  have oal := shape.listAlign _ o2 o3
  have otop := shape.listTop _ o2 o3
  have ocap := heap.bound _ o2 o3
  have mb : (0xff6000 : Nat) ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have mb2 : MEMORY_BYTES < 2^64 := by unfold MEMORY_BYTES; omega
  have sd := startAt_nat heap at24.drawn (by omega) d3
  have so := startAt_nat heap at24.partner (by omega) o3
  have xn : (s.getReg .x13).toNat = x := by
    rw [at24.step, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have disp : (TopSeek.displacement s).toNat = 32 * (x / 2) := by
    rw [TopSeek.displacement, disp_nat _ (by rw [xn]; exact small), xn]
  have curN : (TopSeek.current s).toNat = listStart r (drawChild j x) + 32 * (x / 2) := by
    rw [TopSeek.current, BitVec.toNat_add, sd, disp, Nat.mod_eq_of_lt (by omega)]
  have sideN : (s.getReg .x14 <<< (5 : Nat)).toNat = 32 * (x % 2) := by
    rw [side_nat _ (by rw [at24.side]; omega), at24.side]
  have limN : (TopSeek.limit s).toNat = listStart r (otherChild j x) + 32 * owed x := by
    rw [TopSeek.limit, BitVec.toNat_add, BitVec.toNat_add, so, disp, sideN,
      Nat.mod_eq_of_lt (by unfold owed at ho; omega), Nat.mod_eq_of_lt (by unfold owed at ho; omega)]
    unfold owed; omega
  have slotN (i : Nat) (hi : p + i ≤ owed x) :
      (s.getReg .x16 + BitVec.ofNat 64 (32*i)).toNat = listStart r (otherChild j x) + 32 * (p + i) := by
    rw [BitVec.toNat_add, at24.cursor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 32*i) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨t, k, run, keep, x4, x13, x14, x20, out⟩ :=
    draw_scan code pc mode (by rw [at24.partner]; exact frame_span o3)
      (by rw [at24.drawn]; exact frame_span d3)
      (by unfold Span; rw [curN]; omega) (owed x - p)
      (by rw [limN, at24.cursor]; omega)
      (fun i hi => by unfold Span; rw [slotN i (by omega)]; omega)
  refine ⟨t, 10 + k, run, keep, x4, x13, x14, x20, curN, ?_⟩
  rcases out with ⟨tpc, hk⟩ | ⟨tpc, i, hi, hk, x16, same, before⟩
  · exact .inl ⟨tpc, by omega⟩
  · refine .inr ⟨tpc, i, by omega, by omega, ?_, agreeAt_of_scan keep x20 x16 same, same, before⟩
    rw [x16, slotN (i+1) (by omega)]; ring

#print axioms draw_at

end Alias29.U2752.SignerLog.HT3Walk
