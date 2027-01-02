import VerifierCompare2752
import VerifierTopCode
import VerifierTopWords

/-! The last HT3 range check and the choice of which child goes first.
There are no stores or HASH calls on either path. -/
namespace Alias29.U2752.Verifier.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup Alias29.Images.Pk
open Uniform2752.Digest (Token)
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-- Field 139 in its two little-endian scratch words, the saved digest
token, the running child, and the original key. Any x22 is allowed. -/
structure Entry (s : MachineState) (q : Field139) (m : Token) (x : Node)
    (pk : PublicKey) : Prop where
  pc : s.pc = 12000
  field : wide (s.getMem 12608) (s.getMem 12616) = q.val
  mark : (s.getMem 4384).toNat = m.val
  low : s.getReg .x20 = nodeLo0 x
  high : s.getReg .x21 = nodeLo1 x
  key : KeyExit.Stored s pk

def ordered (dir : Word) (x y : Node) : Pair :=
  if dir.toNat % 2 = 0 then (x, y) else (y, x)

def count (dir : Word) := if dir.toNat % 2 = 0 then 61 else 62

variable {s t : MachineState} {q : Field139} {m : Token} {x : Node} {pk : PublicKey}

/-- Just before the 19-bit shift, the two words contain the
quotient with its two missing digits restored. -/
private theorem Entry.digits (e : Entry s q m x pk) :
    ∃ t, Steps image s 43 76 t ∧ t.pc = 12172 ∧
      wide (t.getReg .x6) (t.getReg .x7) = upper q m x pk ∧
      t.getReg .x20 = nodeLo0 x ∧ t.getReg .x21 = nodeLo1 x ∧
      t.getReg .x22 = s.getReg .x22 ∧ ∀ p, t.getMem p = s.getMem p := by
  let u := loadToken.res.toState s
  let v := restoreDigit.res.toState u
  let w := expand.res.toState v
  have su := symRun_sound loadToken (partAt 0 17 (by decide)) s e.pc trivial
  have uv := symRun_sound restoreDigit (partAt 17 19 (by decide)) u rfl trivial
  have vw := symRun_sound expand (partAt 36 7 (by decide)) v rfl trivial
  have a : wide (v.getReg .x7) (v.getReg .x8) = q.val * 75723 + m.val := by
    have fit : wide (s.getMem 12608) (s.getMem 12616) * (75723#64).toNat +
        (s.getMem 4384).toNat < 2^128 := by
      rw [e.field, e.mark, show (75723#64).toNat = 75723 by rfl]
      have := q.isLt
      have := m.isLt
      omega
    rw [← e.field, ← e.mark]
    exact expand_eq _ _ _ _ fit
  have b : (v.getReg .x6).toNat = digit x pk := by
    change ((rem5 (rem5 (s.getMem 32) + rem5 (s.getMem 40) + 5#64 -
      rem5 ((s.getReg .x20 >>> 19) + (rem5 (s.getReg .x21) <<< 1))) <<< 19) >>> 19).toNat = _
    rw [e.key.low, e.key.high, e.low, e.high]
    exact restore_eq x pk
  have eq : wide (v.getReg .x7) (v.getReg .x8) * (v.getReg .x9).toNat +
      (v.getReg .x6).toNat = upper q m x pk := by
    rw [a, b, show (v.getReg .x9).toNat = 5 by rfl]
    rfl
  refine ⟨w, (su.trans uv).trans vw, rfl, ?_, e.low, e.high, rfl, fun _ => rfl⟩
  rw [← eq]
  exact expand_eq _ _ _ _ (eq.trans_lt ((upper_lt q m x pk).trans (by decide)))

/-- The unsigned branch compares the high eight bits before the
low 19 bits are inserted. This is equivalent to testing the full
natural-number candidate against the exact node radix. -/
private theorem Entry.guard (e : Entry s q m x pk) :
    let n := candidate q m x pk
    ∃ t, Steps image s 50 83 t ∧ t.pc = (if n < 131 * 2^120 then 12212 else 12200) ∧
      t.getReg .x6 ||| ((t.getReg .x20 <<< 45) >>> 45) = nodeLo0 (BitVec.ofNat 128 n) ∧
      t.getReg .x7 = nodeLo1 (BitVec.ofNat 128 n) ∧
      t.getReg .x20 = nodeLo0 x ∧ t.getReg .x21 = nodeLo1 x ∧
      t.getReg .x22 = s.getReg .x22 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u, su, pc, val, lo, hi, dir, mem⟩ := e.digits
  have st := symRun_sound check (partAt 43 7 (by decide)) u pc trivial
  have fit := val.trans_lt (upper_lt q m x pk)
  have restored := inserted_eq _ _ x fit
  rw [val] at restored
  obtain ⟨left, right⟩ := limbs _ _ _ restored
  refine ⟨_, su.trans st, ?_, ?_, right, lo, hi, dir, mem⟩
  · change (if (shifted (u.getReg .x6) (u.getReg .x7) >>> 56).ult 131#64
      then (12212 : Word) else 12200) = _
    simp only [bv_ult_eq, decide_eq_true_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      shifted_eq _ _ fit, val, show (131#64).toNat = 131 by rfl, candidate]
    exact if_congr (by omega) rfl rfl
  · change (u.getReg .x6 <<< 19) ||| ((u.getReg .x20 <<< 45) >>> 45) = _
    rw [lo]
    exact left

structure Rejected (s t : MachineState) : Prop where
  steps : Steps image s 52 85 t
  pc : t.pc = 12208
  halt : fetch image t = some (.base .ECALL)
  mode : t.getReg .x5 = 1
  status : t.getReg .x10 = 1
  mem : ∀ p, t.getMem p = s.getMem p

theorem Entry.reject (e : Entry s q m x pk) (bad : 131 * 2^120 ≤ candidate q m x pk) :
    ∃ t, Rejected s t := by
  obtain ⟨u, su, pc, _, _, _, _, _, mem⟩ := e.guard
  rw [if_neg (not_lt.mpr bad)] at pc
  have tail := symRun_sound deny (partAt 50 3 (by decide)) u pc trivial
  exact ⟨_, su.trans tail, rfl, symRun_ecall deny (partAt 50 3 (by decide)) u trivial rfl,
    rfl, rfl, mem⟩

/-- On success, reach the comparison suffix with exactly the ordered
pair and the two original key words. Direction one takes an extra JAL. -/
theorem Entry.advance (e : Entry s q m x pk) (ok : candidate q m x pk < 131 * 2^120) :
    let k := count (s.getReg .x22)
    let y := BitVec.ofNat 128 (candidate q m x pk)
    ∃ t, Steps image s k (k+33) t ∧
      Compare.Entry t (ordered (s.getReg .x22) x y) pk ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u, su, pc, left, right, lo, hi, dir, mem⟩ := e.guard
  rw [if_pos ok] at pc
  let v := order.res.toState u
  have uv := symRun_sound order (partAt 53 7 (by decide)) u pc trivial
  have branch : v.pc = if (s.getReg .x22).toNat % 2 = 0 then 12260 else 12240 := by
    change (if (u.getReg .x22 &&& 1#64) == 0#64 then (12260 : Word) else 12240) = _
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and, dir,
      show (1#64).toNat = 1 by rfl, show (0#64).toNat = 0 by rfl, Nat.and_one_is_mod]
  have key : KeyExit.Stored u pk := e.key.keep (mem 32) (mem 40)
  dsimp only [count, ordered]
  split
  · rename_i even
    have run := symRun_sound currentFirst (partAt 65 4 (by decide)) v
      (branch.trans (if_pos even)) trivial
    exact ⟨_, (su.trans uv).trans run, ⟨rfl, ⟨lo, hi, left, right⟩,
      key.keep rfl rfl⟩, mem⟩
  · rename_i odd
    have run := symRun_sound otherFirst (partAt 60 5 (by decide)) v
      (branch.trans (if_neg odd)) trivial
    exact ⟨_, (su.trans uv).trans run, ⟨rfl, ⟨left, right, lo, hi⟩,
      key.keep rfl rfl⟩, mem⟩

end Alias29.U2752.Verifier.Last
