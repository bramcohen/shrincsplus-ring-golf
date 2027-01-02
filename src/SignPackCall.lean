import SignPackBits
import PackHornerRun2752
namespace Alias29.U2752.Signer.PackDigit
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 900000

variable {s t : MachineState} {w p i j : Nat}

def cost (w p : Nat) := splitCost w + if w = 0 then 0 else Insert.cost p

def changeAt (s : MachineState) (w p : Nat) (a : Word) : Word :=
  if w = 0 then 0 else Insert.patch p (low s w) (mid s w) a

structure Output (s t : MachineState) (w p : Nat) : Prop where
  pc : t.pc = 0x6998
  regs : Keep s t
  fields : t.getReg .x3 = s.getReg .x3 - 24
  cursor : t.getReg .x4 = word p
  upper : t.getReg .x14 = (field s).extractLsb' w 64
  mem : ∀ a, t.getMem a = s.getMem a ||| changeAt s w p a

theorem Output.frame (out : Output s t w p) (lo : 640 ≤ p) (hi : p ≤ 21032)
    (a : Word) (away : a.toNat < 80 ∨ 2832 ≤ a.toNat) : t.getMem a = s.getMem a := by
  rw [out.mem, changeAt, Insert.patch_zero lo hi _ _ _ away, ite_self]
  exact BitVec.or_zero

theorem Output.high_nat (out : Output s t w p) (fits : (field s).toNat < 2^(64+w)) :
    (t.getReg .x14).toNat = (field s).toNat / 2^w := by
  rw [out.upper, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity : 0 < (2 : Nat)^w)).mpr
      (by rw [← pow_add]; exact fits))]

theorem changeAt_bit (s : MachineState) (lim : w < 128) (hp : p ≤ 21032)
    (hj : j < 354) (hi : i < 64) :
    (changeAt s w p (word (8*j))).getLsbD i =
      if p ≤ 64*j+i ∧ 64*j+i < p+w then (field s).getLsbD (64*j+i-p) else false := by
  rw [changeAt]
  split
  · rw [if_neg (by omega : ¬(p ≤ 64*j+i ∧ 64*j+i < p+w))]
    rw [show (0 : Word) = 0#64 from rfl, BitVec.getLsbD_zero]
  · rw [patch_bit _ _ hp hj hi, low_bit s lim]
    split_ifs <;> first | rfl | omega

/-- The OR uses the input field at exactly the requested bit positions.
A caller with the prior bits there cleared obtains ordinary insertion. -/
theorem Output.bit (out : Output s t w p) (lim : w < 128) (hp : p ≤ 21032)
    (hj : j < 354) (hi : i < 64) :
    (t.getMem (word (8*j))).getLsbD i =
      ((s.getMem (word (8*j))).getLsbD i ||
        if p ≤ 64*j+i ∧ 64*j+i < p+w then (field s).getLsbD (64*j+i-p) else false) := by
  rw [out.mem, BitVec.getLsbD_or, changeAt_bit s lim hp hj hi]

theorem run (pc : s.pc = 0x68e4) (h : room s) (width : (s.getReg .x6).toNat = w)
    (lim : w < 128) (skip : w ≠ 64) (pos : (s.getReg .x4).toNat = p+w)
    (hp : p ≤ 21032) (fits : (field s).toNat < 2^(64+w)) :
    ∃ t, Steps image s (cost w p) (cost w p) t ∧ Output s t w p := by
  have r := Split.run pc h width lim skip
  rw [Split.ResultAt, if_pos ((checked_iff s lim).mpr fits)] at r
  obtain ⟨u,a,b⟩ := r
  unfold cost
  by_cases zero : w = 0
  · rw [if_pos zero, Nat.add_zero]
    refine ⟨u, a, ⟨b.pc.trans (if_pos zero), b.regs, b.fields, ?_,
      b.hi.trans (high_eq s lim), ?_⟩⟩
    · rw [b.cursor, BitVec.toNat_eq, pos, zero, nat_word (by omega), Nat.add_zero]
    · intro x
      rw [b.mem, changeAt, if_pos zero]
      exact BitVec.or_zero.symm
  rw [if_neg zero]
  have endBit : (u.getReg .x4).toNat = p + (u.getReg .x6).toNat := by rw [b.cursor, pos, b.width]
  obtain ⟨v,c,d⟩ := Insert.run (b.pc.trans (if_neg zero)) endBit hp
  refine ⟨_, a.trans c, ⟨d.pc, b.regs.trans d.regs, d.fields.trans b.fields, d.cursor,
    d.high.trans (b.hi.trans (high_eq s lim)), ?_⟩⟩
  intro x
  rw [d.mem, b.mem, (b.pair zero).1, (b.pair zero).2, changeAt, if_neg zero]

/-- A nonzero discarded bit takes the early failure branch before any
output store. This path does not need a valid strip cursor. -/
theorem rejected (pc : s.pc = 0x68e4) (h : room s) (width : (s.getReg .x6).toNat = w)
    (lim : w < 128) (skip : w ≠ 64) (tooBig : 2^(64+w) ≤ (field s).toNat) :
    ∃ t, Steps image s (failureCost s w) (failureCost s w) t ∧ Split.State s t w ∧ t.pc = 0x68dc := by
  have r := Split.run pc h width lim skip
  rw [Split.ResultAt, if_neg (mt (checked_iff s lim).mp (not_lt.mpr tooBig))] at r
  exact r
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096

variable {s t u : MachineState} {w p : Nat}

def nextHigh (s : MachineState) (w : Nat) :=
  PackHorner.high s * (s.getReg .x7).toNat + (field s).toNat / 2^w

structure Return (s t : MachineState) (w p : Nat) : Prop where
  pc : t.pc = s.getReg .x31
  regs : Keep s t
  fields : t.getReg .x3 = s.getReg .x3 - 24
  cursor : t.getReg .x4 = s.getReg .x4 - s.getReg .x6
  value : PackHorner.high t = nextHigh s w
  carry : t.getReg .x14 = 0
  digit : (field s).toNat / 2^w < (s.getReg .x7).toNat
  low : ∀ a : Word, a.toNat < 0x72000 ∨ 0x720d0 ≤ a.toNat →
    t.getMem a = s.getMem a ||| changeAt s w p a

theorem Return.frame (out : Return s t w p) (lo : 640 ≤ p) (hi : p ≤ 21032)
    (a : Word) (outside : a.toNat < 80 ∨ 2832 ≤ a.toNat)
    (away : a.toNat < 0x72000 ∨ 0x720d0 ≤ a.toNat) : t.getMem a = s.getMem a := by
  rw [out.low a away, changeAt, Insert.patch_zero lo hi _ _ _ outside, ite_self]
  exact BitVec.or_zero

/-- The returned strip has the same low-bit update as the intermediate
state at Horner entry. The accumulator stores are disjoint. -/
theorem Return.bit {i j : Nat} (out : Return s t w p) (lim : w < 128) (hp : p ≤ 21032)
    (hj : j < 354) (hi : i < 64) :
    (t.getMem (word (8*j))).getLsbD i =
      ((s.getMem (word (8*j))).getLsbD i ||
        if p ≤ 64*j+i ∧ 64*j+i < p+w then (field s).getLsbD (64*j+i-p) else false) := by
  have low : (word (8*j)).toNat < 0x72000 := by rw [nat_word (by omega)]; omega
  rw [out.low _ (.inl low), BitVec.getLsbD_or, changeAt_bit s lim hp hj hi]

theorem Output.update (out : Output s u w p) (lo : 640 ≤ p) (hi : p ≤ 21032)
    (fit : (field s).toNat < 2^(64+w)) :
    PackHorner.update u = nextHigh s w := by
  have eq : PackHorner.high u = PackHorner.high s :=
    PackHorner.high_congr (fun a low _ => out.frame lo hi a (.inr (by omega)))
  rw [PackHorner.update, eq, out.regs .x7 (by decide), out.high_nat fit]
  rfl

theorem returned (out : Output s u w p) (done : PackHorner.Done u t)
    (width : (s.getReg .x6).toNat = w) (pos : (s.getReg .x4).toNat = p+w)
    (lo : 640 ≤ p) (hi : p ≤ 21032) (fit : (field s).toNat < 2^(64+w))
    (digit : (field s).toNat / 2^w < (s.getReg .x7).toNat) :
    Return s t w p := by
  refine ⟨done.pc.trans (out.regs .x31 (by decide)), out.regs.trans ?_,
    (done.regs .x3 (by decide)).trans out.fields, ?_,
    done.value.trans (out.update lo hi fit), done.carry, digit,
    fun a ha => (done.frame a ha).trans (out.mem a)⟩
  · intro r hr
    apply done.regs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [done.regs .x4 (by decide), out.cursor, BitVec.toNat_eq, nat_word (by omega),
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega

/-- With the wire digit and accumulator in range, the call returns to
x31 with the updated high accumulator and all low-strip writes intact. -/
theorem success (pc : s.pc = 0x68e4) (h : room s) (width : (s.getReg .x6).toNat = w)
    (lim : w < 128) (skip : w ≠ 64) (pos : (s.getReg .x4).toNat = p+w)
    (lo : 640 ≤ p) (hi : p ≤ 21032) (base : s.getReg .x5 = 0x72000)
    (stop : s.getReg .x8 = 0x720d0) (link : (s.getReg .x31).toNat%2 = 0)
    (digit : (field s).toNat / 2^w < (s.getReg .x7).toNat)
    (capacity : nextHigh s w < 2^(64*26)) :
    ∃ t, Steps image s (cost w p + 238) (cost w p + 394) t ∧ Return s t w p := by
  have fit : (field s).toNat < 2^(64+w) := by
    rw [pow_add]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2 : Nat)^w)).mp
      (lt_trans digit (s.getReg .x7).isLt)
  obtain ⟨u,a,out⟩ := run pc h width lim skip pos hi fit
  obtain ⟨t,b,done⟩ := PackHorner.run out.pc ((out.regs .x5 (by decide)).trans base)
    ((out.regs .x8 (by decide)).trans stop)
    (by rw [out.high_nat fit, out.regs .x7 (by decide)]; exact digit)
    (by rw [out.update lo hi fit]; exact capacity)
    (by rw [out.regs .x31 (by decide)]; exact link)
  exact ⟨_, a.trans b, returned out done width pos lo hi fit digit⟩

theorem cost_le (w p : Nat) : cost w p ≤ 38 := by
  unfold cost splitCost Insert.cost
  split_ifs <;> decide

/-- A control and price contract for schedules that also allow malformed
fields, an out-of-range digit or a full accumulator. -/
theorem checkedCall (s : MachineState) (pc : s.pc = 0x68e4)
    (start : 0x70000 ≤ (s.getReg .x3).toNat) (last : (s.getReg .x3).toNat ≤ 0x710c8)
    (aligned : (s.getReg .x3).toNat % 8 = 0)
    (lim : (s.getReg .x6).toNat < 128) (skip : (s.getReg .x6).toNat ≠ 64)
    (roomLeft : 640 + (s.getReg .x6).toNat ≤ (s.getReg .x4).toNat)
    (endBit : (s.getReg .x4).toNat ≤ 21032) (base : s.getReg .x5 = 0x72000)
    (stop : s.getReg .x8 = 0x720d0) (link : (s.getReg .x31).toNat % 2 = 0) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ 432 ∧ t.getReg .x1 = s.getReg .x1 ∧
      (t.pc = 0x68dc ∨ ∃ w p, w = (s.getReg .x6).toNat ∧ (s.getReg .x4).toNat = p+w ∧
        640 ≤ p ∧ p ≤ 21032 ∧ Return s t w p) := by
  let w := (s.getReg .x6).toNat
  let p := (s.getReg .x4).toNat - w
  have pos : (s.getReg .x4).toNat = p+w := by unfold p w; omega
  have hi : p ≤ 21032 := by omega
  have lo : 640 ≤ p := by unfold p w; omega
  have h : room s := ⟨start,last,aligned⟩
  by_cases fit : (field s).toNat < 2^(64+w)
  · obtain ⟨u,r,out⟩ := run pc h rfl lim skip pos hi fit
    have bound := cost_le (s.getReg .x6).toNat p
    have b := (out.regs .x5 (by decide)).trans base
    have z := (out.regs .x8 (by decide)).trans stop
    have a := out.regs .x1 (by decide)
    by_cases digit : (u.getReg .x14).toNat < (u.getReg .x7).toNat
    · by_cases cap : PackHorner.update u < 2^(64*26)
      · obtain ⟨t,q,done⟩ := PackHorner.run out.pc b z digit cap
          (by rw [out.regs .x31 (by decide)]; exact link)
        have ans := returned out done rfl pos lo hi fit (by
          rw [out.high_nat fit, out.regs .x7 (by decide)] at digit
          exact digit)
        exact ⟨_,_,_,r.trans q, by omega, by omega, ans.regs .x1 (by decide),
          .inr ⟨_,_,rfl,pos,lo,hi,ans⟩⟩
      · obtain ⟨t,q,fail,_,_,written⟩ := PackHorner.overflow out.pc b z digit (not_lt.mp cap)
        exact ⟨_,_,_, r.trans q, by omega, by omega, (written.regs .x1 (by decide)).trans a, .inl fail⟩
    · exact ⟨_,_,_,r.trans (PackHorner.invalid out.pc (not_lt.mp digit)), le_rfl, by omega, a, .inl rfl⟩
  · obtain ⟨t,r,out,fail⟩ := rejected pc h rfl lim skip (not_lt.mp fit)
    refine ⟨_,_,_,r,le_rfl,?_,out.regs .x1 (by decide),.inl fail⟩
    unfold failureCost
    split_ifs <;> decide

/-- Register projection for schedules that price calls independently of the
data relation. -/
theorem call (s : MachineState) (pc : s.pc = 0x68e4)
    (start : 0x70000 ≤ (s.getReg .x3).toNat) (last : (s.getReg .x3).toNat ≤ 0x710c8)
    (aligned : (s.getReg .x3).toNat % 8 = 0)
    (lim : (s.getReg .x6).toNat < 128) (skip : (s.getReg .x6).toNat ≠ 64)
    (roomLeft : 640 + (s.getReg .x6).toNat ≤ (s.getReg .x4).toNat)
    (endBit : (s.getReg .x4).toNat ≤ 21032) (base : s.getReg .x5 = 0x72000)
    (stop : s.getReg .x8 = 0x720d0) (link : (s.getReg .x31).toNat % 2 = 0) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ 432 ∧ t.getReg .x1 = s.getReg .x1 ∧
      (t.pc = 0x68dc ∨ (t.pc = s.getReg .x31 ∧ t.getReg .x3 = s.getReg .x3 - 24 ∧
        t.getReg .x4 = s.getReg .x4 - s.getReg .x6 ∧
        ∀ r : Reg, r ∈ [.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x31] → t.getReg r = s.getReg r)) := by
  obtain ⟨t,d,c,run,dc,cap,ra,exit⟩ :=
    checkedCall s pc start last aligned lim skip roomLeft endBit base stop link
  refine ⟨t,d,c,run,dc,cap,ra,?_⟩
  rcases exit with bad | ⟨w,p,_,_,_,_,out⟩
  · exact .inl bad
  · exact .inr ⟨out.pc, out.fields, out.cursor,
      fun x hx => out.regs x (List.mem_cons.mpr (.inr hx))⟩
end
end Alias29.U2752.Signer.PackDigit
