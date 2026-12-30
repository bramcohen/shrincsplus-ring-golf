import SignLogHT3JoinMem2752
import SignLogHT3WalkDrawAt2752

/-!
The numbers the mode-one draw path reads at a join `f` whose children are finished
(docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Join phase design", check 1). With x8 the
partner child's frame, x9 the drawn child's frame and x13 = STEP `x`:

* `total` is the sum of the children's complete counts; `done` iff `x ≥ total`;
* `current` is the drawn record `x/2`; `long` iff `x/2 ≥ c draw`;
* `limit` is partner record `owed x`; `within` iff `owed x < c other`;
* `clipped` (not long) is partner record `min (owed x) (c other)`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {q s u : MachineState} {M : Nat → Nat} {c st : Nat → Nat} {cur : Nat → Word} {f x : Nat}

/-- The registers of the draw path. -/
structure DrawRegs (u : MachineState) (f x : Nat) : Prop where
  drawn : u.getReg .x9 = frame (drawChild f x)
  partner : u.getReg .x8 = frame (otherChild f x)
  step : u.getReg .x13 = BitVec.ofNat 64 x
  side : (u.getReg .x14).toNat = x % 2

section
variable (heap : HeapUpTo f q s c st cur) (mem : JMem q s f c) (shape : Shape q M)
  (top : ∀ j, 2 ≤ j → j < 824 → listStart q j + 72 * cap j ≤ 2^24) (um : u.mem = s.mem)
include heap mem shape top um

theorem word_done {k : Nat} (fk : f < k) (hk : k < 824) (d : Nat) :
    TopSeek.word u (frame k) d = TopSeek.word s (frame k) d := by
  simp only [TopSeek.word, MachineState.getMem, um]

theorem complete_nat {reg : Reg} {k : Nat} (h : u.getReg reg = frame k) (fk : f < k) (hk : k < 824) :
    (TopSeek.complete u reg).toNat = listStart q k + 32 * c k := by
  rw [TopSeek.complete, h, word_done heap mem shape top um fk hk, ← read_frame s hk 44 (by decide)]
  exact (mem.done k fk hk).complete

theorem start_nat {reg : Reg} {k : Nat} (h : u.getReg reg = frame k) (fk : f < k) (hk : k < 824) :
    (TopSeek.startAt u reg).toNat = listStart q k := by
  rw [TopSeek.startAt, TopSeek.first, h, toNat_zext32, ← heap.start k (by omega) hk]
  unfold listStart; simp only [MachineState.getMem, um]

theorem total_nat (lo : 1 ≤ f) (hf : f < 412) (regs : DrawRegs u f x) :
    (TopSeek.total u).toNat = c (2*f) + c (2*f+1) := by
  have d2 : f < drawChild f x := by unfold drawChild; omega
  have d3 : drawChild f x < 824 := by unfold drawChild; omega
  have o2 : f < otherChild f x := by unfold otherChild; omega
  have o3 : otherChild f x < 824 := by unfold otherChild; omega
  have cd := complete_nat heap mem shape top um regs.drawn d2 d3
  have co := complete_nat heap mem shape top um regs.partner o2 o3
  have sd := start_nat heap mem shape top um regs.drawn d2 d3
  have so := start_nat heap mem shape top um regs.partner o2 o3
  have bd := mem.bound _ d2 d3
  have bo := mem.bound _ o2 o3
  have td := top _ (by omega) d3
  have tO := top _ (by omega) o3
  unfold TopSeek.total
  have h1 : (TopSeek.complete u .x8 - TopSeek.startAt u .x8).toNat =
      listStart q (otherChild f x) + 32 * c (otherChild f x) - listStart q (otherChild f x) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, co, so]; omega), co, so]
  have h2 : (TopSeek.complete u .x8 - TopSeek.startAt u .x8 + TopSeek.complete u .x9).toNat =
      (listStart q (otherChild f x) + 32 * c (otherChild f x) - listStart q (otherChild f x)) +
        (listStart q (drawChild f x) + 32 * c (drawChild f x)) := by
    rw [BitVec.toNat_add, h1, cd, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h2, sd]; omega), h2, sd]
  have e : listStart q (otherChild f x) + 32 * c (otherChild f x) - listStart q (otherChild f x) +
      (listStart q (drawChild f x) + 32 * c (drawChild f x)) - listStart q (drawChild f x) =
      32 * (c (2*f) + c (2*f+1)) := by
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have e1 : otherChild f x = 2*f+1 := by unfold otherChild; omega
      have e2 : drawChild f x = 2*f := by unfold drawChild; omega
      rw [e1, e2]; omega
    · have e1 : otherChild f x = 2*f := by unfold otherChild; omega
      have e2 : drawChild f x = 2*f+1 := by unfold drawChild; omega
      rw [e1, e2]; omega
  rw [e]
  omega

theorem done_iff (lo : 1 ≤ f) (hf : f < 412) (regs : DrawRegs u f x) (hx : x < 2^32) :
    TopSeek.done u = true ↔ c (2*f) + c (2*f+1) ≤ x := by
  have t := total_nat heap mem shape top um lo hf regs
  unfold TopSeek.done
  rw [regs.step]
  simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, t, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show x < 2^64 by omega)]
  omega

theorem current_nat (lo : 1 ≤ f) (hf : f < 412) (regs : DrawRegs u f x) (hx : x < 2^32) :
    (TopSeek.current u).toNat = listStart q (drawChild f x) + 32 * (x / 2) := by
  have d2 : f < drawChild f x := by unfold drawChild; omega
  have d3 : drawChild f x < 824 := by unfold drawChild; omega
  have sd := start_nat heap mem shape top um regs.drawn d2 d3
  have td := top _ (by omega) d3
  have xn : (u.getReg .x13).toNat = x := by
    rw [regs.step, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have disp : (TopSeek.displacement u).toNat = 32 * (x / 2) := by
    rw [TopSeek.displacement, disp_nat _ (by rw [xn]; exact hx), xn]
  rw [TopSeek.current, BitVec.toNat_add, sd, disp, Nat.mod_eq_of_lt (by omega)]

theorem long_iff (lo : 1 ≤ f) (hf : f < 412) (regs : DrawRegs u f x) (hx : x < 2^32) :
    TopSeek.long u = true ↔ c (drawChild f x) ≤ x / 2 := by
  have d2 : f < drawChild f x := by unfold drawChild; omega
  have d3 : drawChild f x < 824 := by unfold drawChild; omega
  have cu := current_nat heap mem shape top um lo hf regs hx
  have cd := complete_nat heap mem shape top um regs.drawn d2 d3
  unfold TopSeek.long
  simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, cu, cd]
  omega

theorem limit_nat (lo : 1 ≤ f) (hf : f < 412) (regs : DrawRegs u f x) (hx : x < 2^32) :
    (TopSeek.limit u).toNat = listStart q (otherChild f x) + 32 * owed x := by
  have o2 : f < otherChild f x := by unfold otherChild; omega
  have o3 : otherChild f x < 824 := by unfold otherChild; omega
  have so := start_nat heap mem shape top um regs.partner o2 o3
  have tO := top _ (by omega) o3
  have xn : (u.getReg .x13).toNat = x := by
    rw [regs.step, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have disp : (TopSeek.displacement u).toNat = 32 * (x / 2) := by
    rw [TopSeek.displacement, disp_nat _ (by rw [xn]; exact hx), xn]
  have sideN : (u.getReg .x14 <<< (5 : Nat)).toNat = 32 * (x % 2) := by
    rw [side_nat _ (by rw [regs.side]; omega), regs.side]
  rw [TopSeek.limit, BitVec.toNat_add, BitVec.toNat_add, so, disp, sideN,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold owed; omega

theorem within_iff (lo : 1 ≤ f) (hf : f < 412) (regs : DrawRegs u f x) (hx : x < 2^32) :
    TopSeek.within u = true ↔ owed x < c (otherChild f x) := by
  have o2 : f < otherChild f x := by unfold otherChild; omega
  have o3 : otherChild f x < 824 := by unfold otherChild; omega
  have li := limit_nat heap mem shape top um lo hf regs hx
  have co := complete_nat heap mem shape top um regs.partner o2 o3
  unfold TopSeek.within
  simp only [BitVec.ult, decide_eq_true_eq, li, co]
  omega

theorem clipped_nat (lo : 1 ≤ f) (hf : f < 412) (regs : DrawRegs u f x) (hx : x < 2^32)
    (mode : u.getReg .x7 ≠ 0) (short : TopSeek.long u = false) :
    (TopSeek.clipped u).toNat =
      listStart q (otherChild f x) + 32 * min (owed x) (c (otherChild f x)) := by
  have o2 : f < otherChild f x := by unfold otherChild; omega
  have o3 : otherChild f x < 824 := by unfold otherChild; omega
  have bt : TopSeek.batch u = true := bne_iff_ne.mpr mode
  have li := limit_nat heap mem shape top um lo hf regs hx
  have co := complete_nat heap mem shape top um regs.partner o2 o3
  have wi := within_iff heap mem shape top um lo hf regs hx
  unfold TopSeek.clipped
  by_cases w : TopSeek.within u = true
  · rw [if_neg (by simp [bt, short, w]), li]
    have := wi.mp w; rw [Nat.min_eq_left (by omega)]
  · rw [if_pos (by simp [bt, short, Bool.eq_false_iff.mpr w]), co]
    have : ¬ owed x < c (otherChild f x) := fun h => w (wi.mpr h)
    rw [Nat.min_eq_right (by omega)]

end

#print axioms total_nat
#print axioms done_iff
#print axioms long_iff
#print axioms clipped_nat

end Alias29.U2752.SignerLog.HT3Walk
