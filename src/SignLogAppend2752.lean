import SignLogKeys2752

/-!
The log invariant across the two append routines (`FSOwnerImage2752.md` §2: "the tracked part of
the log may grow only in the two append routines").

* `keys_first`, `keys_owner`: a first-stage (owner-stage) failure prepended to the history appends
  `branch p` (`leaf p`) to the keys.
* `branch_point`, `leaf_point`: if the word read by the append is `pos p`, the appended key is
  `branch p` (`leaf p`).
* `inv_branch`, `inv_owner`: from `LogInv fs s` with room, a run of `Log.branch` (`Log.owner`) from
  `0x8cd8` (`0x8ce8`) reaches `retry` (`0x1450`) with `LogInv ((p,.first) :: fs)`
  (`((p,.owner) :: fs)`), every word other than the count and the new slot unchanged.
-/

namespace Alias29.U2752.SignerLog.Keys
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (RegsPreserved)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.SignerLog.Log (count entry LOG Appended)

theorem keys_first (fs : History Place) (p : Place) :
    keys ((p, .first) :: fs) = keys fs ++ [branch p] := by
  simp [keys, List.reverse_cons, List.filterMap_append, entryKey]

theorem keys_owner (fs : History Place) (p : Place) :
    keys ((p, .owner) :: fs) = keys fs ++ [leaf p] := by
  simp [keys, List.reverse_cons, List.filterMap_append, entryKey]

theorem branch_point (x : Word) (p : Place) (h : x.toNat = pos p) :
    (x >>> 9) <<< 1 = BitVec.ofNat 64 (branch p) := by
  apply BitVec.eq_of_toNat_eq
  have := pos_lt p
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, h,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  unfold branch
  omega

theorem leaf_point (x : Word) (p : Place) (h : x.toNat = pos p) :
    x <<< 1 ||| 1#64 = BitVec.ofNat 64 (leaf p) := by
  apply BitVec.eq_of_toNat_eq
  have := pos_lt p
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h]
  rw [show (1 : ℕ) % 2^64 = 1 by norm_num, show pos p <<< 1 % 2^64 = pos p <<< 1 by
      rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (show 1 < 2^1 by norm_num), Nat.shiftLeft_eq]
  unfold leaf
  omega

theorem slot_ne {i n : ℕ} (hi : i < n) (hn : n < 2^20) :
    BitVec.ofNat 64 (0x58208 + 8 * i) ≠ LOG ∧
      BitVec.ofNat 64 (0x58208 + 8 * i) ≠ BitVec.ofNat 64 (0x58208 + 8 * n) := by
  have l : (LOG).toNat = 0x58200 := rfl
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rw [l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- The log holding a list of keys. -/
structure Holds (ks : List ℕ) (s : MachineState) : Prop where
  small : ks.length ≤ 26
  count : count s = ks.length
  entries : ∀ i (hi : i < ks.length), (entry s i).toNat = ks[i]

theorem LogInv.holds {fs : History Place} {s : MachineState} (h : LogInv fs s) :
    Holds (keys fs) s := ⟨h.small, h.count, h.entries⟩

theorem Holds.inv {fs : History Place} {s : MachineState} (h : Holds (keys fs) s) :
    LogInv fs s := ⟨h.small, h.count, h.entries⟩

/-- One appended key keeps the invariant. -/
theorem inv_append {fs : History Place} {s t : MachineState} {k : ℕ} (inv : LogInv fs s)
    (room : (keys fs).length < 26) (hk : k < 2^38) (ap : Appended s t (BitVec.ofNat 64 k)) :
    Holds (keys fs ++ [k]) t := by
  have hs := small_count inv
  refine ⟨by simp; omega, by rw [ap.size, inv.count]; simp, fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases lt : i < (keys fs).length
  · rw [List.getElem_append_left lt]
    have hi' : i < count s := by rw [inv.count]; exact lt
    obtain ⟨n1, n2⟩ := slot_ne hi' hs
    unfold entry
    rw [ap.old _ n1 n2]
    exact inv.entries i lt
  · have e : i = (keys fs).length := by omega
    subst e
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    rw [← inv.count, ap.new, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem inv_stage {fs : History Place} {s : MachineState} {p : Place} {st : Stage}
    {n k : ℕ} (hk : k < 2^38) (hkeys : keys ((p, st) :: fs) = keys fs ++ [k])
    (inv : LogInv fs s) (room : (keys fs).length < 26)
    (run : ∃ t, Steps image s n n t ∧ Appended s t (BitVec.ofNat 64 k)) :
    ∃ t, Steps image s n n t ∧ t.pc = 0x1450#64 ∧ LogInv ((p, st) :: fs) t ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, a ≠ LOG → a ≠ BitVec.ofNat 64 (0x58208 + 8 * count s) → t.getMem a = s.getMem a := by
  obtain ⟨t, stp, ap⟩ := run
  have h := inv_append inv room hk ap
  rw [← hkeys] at h
  exact ⟨t, stp, ap.pc, h.inv, ap.regs, ap.old⟩

theorem inv_branch {fs : History Place} {s : MachineState} {p : Place} (hp : s.pc = 0x8cd8#64)
    (inv : LogInv fs s) (room : (keys fs).length < 26)
    (sp : accessValid (s.getReg .x2 + 0xFFFFFFFFFFFFF810#64) 8 = true)
    (pt : (s.getMem (s.getReg .x2 + 0xFFFFFFFFFFFFF810#64)).toNat = pos p) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = 0x1450#64 ∧ LogInv ((p, .first) :: fs) t ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, a ≠ LOG → a ≠ BitVec.ofNat 64 (0x58208 + 8 * count s) → t.getMem a = s.getMem a := by
  obtain ⟨t, st, ap⟩ := Log.branch s (by rw [hp]; rfl) (small_count inv) sp
  rw [branch_point _ p pt] at ap
  exact inv_stage (by have := pos_lt p; unfold branch; omega) (keys_first fs p) inv room ⟨t, st, ap⟩

theorem inv_owner {fs : History Place} {s : MachineState} {p : Place} (hp : s.pc = 0x8ce8#64)
    (inv : LogInv fs s) (room : (keys fs).length < 26)
    (sp : accessValid (s.getReg .x2 + 0xFFFFFFFFFFFFF810#64) 8 = true)
    (pt : (s.getMem (s.getReg .x2 + 0xFFFFFFFFFFFFF810#64)).toNat = pos p) :
    ∃ t, Steps image s 12 12 t ∧ t.pc = 0x1450#64 ∧ LogInv ((p, .owner) :: fs) t ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, a ≠ LOG → a ≠ BitVec.ofNat 64 (0x58208 + 8 * count s) → t.getMem a = s.getMem a := by
  obtain ⟨t, st, ap⟩ := Log.owner s (by rw [hp]; rfl) (small_count inv) sp
  rw [leaf_point _ p pt] at ap
  exact inv_stage (by have := pos_lt p; unfold leaf; omega) (keys_owner fs p) inv room ⟨t, st, ap⟩

/-- Steps that keep the count and the tracked entries keep the invariant. -/
theorem LogInv.frame {fs : History Place} {s t : MachineState} (h : LogInv fs s)
    (frame : ∀ i ≤ 26, t.getMem (BitVec.ofNat 64 (0x58200 + 8 * i)) =
      s.getMem (BitVec.ofNat 64 (0x58200 + 8 * i))) : LogInv fs t := by
  refine ⟨h.small, ?_, fun i hi => ?_⟩
  · unfold Log.count
    rw [show LOG = BitVec.ofNat 64 (0x58200 + 8 * 0) from rfl, frame 0 (by omega)]
    exact h.count
  · unfold entry
    have := h.small
    rw [show 0x58208 + 8 * i = 0x58200 + 8 * (i + 1) by omega, frame (i+1) (by omega)]
    rw [show 0x58200 + 8 * (i + 1) = 0x58208 + 8 * i by omega]
    exact h.entries i hi

#print axioms keys_first
#print axioms inv_branch
#print axioms inv_owner
#print axioms LogInv.frame

end Alias29.U2752.SignerLog.Keys
