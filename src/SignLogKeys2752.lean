import SignLogSites2752
import Uniform2752PhysPick

/-!
The log keys of `docs/reduction/FSOwnerImage2752.md` §2, and what the log check of
`SignLogRun2752` decides in their terms.

* `pos p = a + 512·(b + 1024·(c + 512·d))` for `p = (a,b,c,d)`; `branch p = 2·(pos p / 512)`,
  `leaf p = 2·pos p + 1`. `branch_eq` (`branch p = branch q ↔ p.2 = q.2`) and `leaf_eq` (injective).
* `keys fs`: the first- and owner-stage failures of `fs`, oldest first, as keys.
* `excluded_iff`: `PhysSelect.excluded fs p ↔ Digest.blocked fs p ∨ branch p ∈ keys fs ∨
  leaf p ∈ keys fs`.
* `branch_word`, `leaf_word`: with `x12 = d`, `x13 = c`, `x16 = b`, `mem[4160] % 512 = a`, the two
  machine keys of `SignLogRun2752` are `branch p` and `leaf p`.
* `LogInv fs s`: the count word is `(keys fs).length ≤ 26` and entry `i` is key `i`.
* `hit_iff`: under `LogInv`, `Log.Hit s ↔ x6 ≠ 0 ∨ branch p ∈ keys fs ∨ leaf p ∈ keys fs`.
* `replay`: **the per-attempt replay fact (g)**. From `0x13bc` with the log invariant, the place in
  `x12, x13, x16, mem[4160]` and `x6 ≠ 0 ↔ Digest.blocked fs p`, the run reaches `restore_target`
  (`0x1220`) when `PhysSelect.kindOf fs p = .skip` and `go_pay` (`0x13c0`) otherwise, in at most
  177 steps, changing only `x5, x6, x7, x21, x22` and no memory.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.Keys
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Digest (Place blocked excludes)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.SignerLog.Log (branchE ownerE pack count entry Hit Hits LOG)

/-! ### Keys -/

def pos (p : Place) : ℕ :=
  p.1.val + 512 * (p.2.1.val + 1024 * (p.2.2.1.val + 512 * p.2.2.2.val))
def branch (p : Place) : ℕ := 2 * (pos p / 512)
def leaf (p : Place) : ℕ := 2 * pos p + 1

theorem pos_lt (p : Place) : pos p < 2^37 := by
  have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.1.isLt; have := p.2.2.2.isLt
  unfold pos; omega

theorem pos_div (p : Place) :
    pos p / 512 = p.2.1.val + 1024 * (p.2.2.1.val + 512 * p.2.2.2.val) := by
  have := p.1.isLt; unfold pos; omega

theorem branch_eq (p q : Place) : branch p = branch q ↔ p.2 = q.2 := by
  unfold branch
  rw [pos_div, pos_div]
  constructor
  · intro h
    have := p.2.1.isLt; have := q.2.1.isLt; have := p.2.2.1.isLt; have := q.2.2.1.isLt
    have hb : p.2.1.val = q.2.1.val := by omega
    have hc : p.2.2.1.val = q.2.2.1.val := by omega
    have hd : p.2.2.2.val = q.2.2.2.val := by omega
    exact Prod.ext (Fin.ext hb) (Prod.ext (Fin.ext hc) (Fin.ext hd))
  · intro h; rw [h]

theorem leaf_eq (p q : Place) : leaf p = leaf q ↔ p = q := by
  unfold leaf
  constructor
  · intro h
    have e : pos p = pos q := by omega
    have b := (branch_eq p q).mp (by unfold branch; rw [e])
    have := p.1.isLt; have := q.1.isLt
    unfold pos at e
    rw [b] at e
    exact Prod.ext (Fin.ext (by omega)) b
  · intro h; rw [h]

def entryKey : Place × Stage → Option ℕ
  | (p, .first) => some (branch p)
  | (p, .owner) => some (leaf p)
  | _ => none

def keys (fs : History Place) : List ℕ := fs.reverse.filterMap entryKey

theorem mem_keys (fs : History Place) (k : ℕ) :
    k ∈ keys fs ↔ ∃ f ∈ fs, entryKey f = some k := by
  simp [keys, List.mem_filterMap]

theorem branch_mem (fs : History Place) (p : Place) :
    branch p ∈ keys fs ↔ ∃ f ∈ fs, f.2 = .first ∧ p.2 = f.1.2 := by
  rw [mem_keys]
  constructor
  · rintro ⟨⟨q, st⟩, hf, he⟩
    cases st <;> simp only [entryKey, Option.some.injEq, reduceCtorEq] at he
    · have := (leaf_eq q q).mpr rfl
      unfold leaf branch at he; omega
    · exact ⟨_, hf, rfl, ((branch_eq q p).mp he).symm⟩
  · rintro ⟨⟨q, st⟩, hf, hs, he⟩
    simp only at hs; subst hs
    exact ⟨_, hf, by simp only [entryKey, Option.some.injEq]; exact (branch_eq q p).mpr he.symm⟩

theorem leaf_mem (fs : History Place) (p : Place) :
    leaf p ∈ keys fs ↔ ∃ f ∈ fs, f.2 = .owner ∧ p = f.1 := by
  rw [mem_keys]
  constructor
  · rintro ⟨⟨q, st⟩, hf, he⟩
    cases st <;> simp only [entryKey, Option.some.injEq, reduceCtorEq] at he
    · exact ⟨_, hf, rfl, ((leaf_eq q p).mp he).symm⟩
    · unfold leaf branch at he; omega
  · rintro ⟨⟨q, st⟩, hf, hs, he⟩
    simp only at hs; subst hs
    exact ⟨_, hf, by simp only [entryKey, Option.some.injEq]; rw [he]⟩

theorem excluded_iff (fs : History Place) (p : Place) :
    Uniform2752.PhysSelect.excluded fs p ↔ blocked fs p ∨ branch p ∈ keys fs ∨ leaf p ∈ keys fs := by
  rw [branch_mem, leaf_mem]
  unfold Uniform2752.PhysSelect.excluded blocked
  constructor
  · rintro ⟨⟨q, st⟩, hf, h⟩
    cases st
    · exact Or.inr (Or.inr ⟨_, hf, rfl, h⟩)
    · exact Or.inr (Or.inl ⟨_, hf, rfl, h⟩)
    · exact Or.inl ⟨_, hf, h⟩
    · exact Or.inl ⟨_, hf, h⟩
  · rintro (⟨⟨q, st⟩, hf, h⟩ | ⟨⟨q, st⟩, hf, hs, h⟩ | ⟨⟨q, st⟩, hf, hs, h⟩)
    · cases st <;> simp only [excludes] at h
      · exact ⟨_, hf, h⟩
      · exact ⟨_, hf, h⟩
    · simp only at hs; subst hs; exact ⟨_, hf, h⟩
    · simp only at hs; subst hs; exact ⟨_, hf, h⟩

/-! ### The machine keys -/

theorem sh (x m n : ℕ) : x <<< m <<< n = x <<< (m + n) := by
  simp only [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]

theorem pos_or (a b c d : ℕ) (ha : a < 512) (hb : b < 1024) (hc : c < 512) :
    ((d <<< 28 ||| c <<< 19) ||| b <<< 9) ||| a = a + 512 * (b + 1024 * (c + 512 * d)) := by
  have e1 : d <<< 28 ||| c <<< 19 = (d <<< 9 ||| c) <<< 19 := by
    rw [Nat.shiftLeft_or_distrib, sh]
  have e2 : d <<< 9 ||| c = c + 512 * d := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (show c < 2^9 by omega), Nat.shiftLeft_eq]; omega
  have e3 : (c + 512 * d) <<< 19 ||| b <<< 9 = (b + 1024 * (c + 512 * d)) <<< 9 := by
    rw [show (c + 512 * d) <<< 19 = ((c + 512 * d) <<< 10) <<< 9 by
        rw [sh],
      ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add_eq_or_of_lt (show b < 2^10 by omega),
      Nat.shiftLeft_eq (c + 512 * d)]
    congr 1
    omega
  rw [e1, e2, e3, ← Nat.shiftLeft_add_eq_or_of_lt (show a < 2^9 by omega), Nat.shiftLeft_eq]
  omega

/-- The registers and reply word that carry a place. -/
structure Carries (s : MachineState) (p : Place) : Prop where
  d : s.getReg .x12 = BitVec.ofNat 64 p.2.2.2.val
  c : s.getReg .x13 = BitVec.ofNat 64 p.2.2.1.val
  b : s.getReg .x16 = BitVec.ofNat 64 p.2.1.val
  a : (s.getMem 4160#64).toNat % 512 = p.1.val

theorem pack_toNat {s : MachineState} {p : Place} (h : Carries s p) : (pack s).toNat = pos p := by
  have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.1.isLt; have := p.2.2.2.isLt
  unfold pack
  rw [h.d, h.c, h.b]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat]
  have m : (s.getMem 4160#64).toNat &&& 511 % 2^64 = p.1.val := by
    rw [show (511 : ℕ) % 2^64 = 2^9 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, ← h.a]
  rw [m]
  have dd : p.2.2.2.val % 2^64 = p.2.2.2.val := Nat.mod_eq_of_lt (by omega)
  have cc : p.2.2.1.val % 2^64 = p.2.2.1.val := Nat.mod_eq_of_lt (by omega)
  have bb : p.2.1.val % 2^64 = p.2.1.val := Nat.mod_eq_of_lt (by omega)
  rw [dd, cc, bb]
  have s1 : p.2.2.2.val <<< 28 % 2^64 = p.2.2.2.val <<< 28 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s2 : p.2.2.1.val <<< 19 % 2^64 = p.2.2.1.val <<< 19 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s3 : p.2.1.val <<< 9 % 2^64 = p.2.1.val <<< 9 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [s1, s2, s3, pos_or _ _ _ _ (by omega) (by omega) (by omega)]
  rfl

theorem branch_word {s : MachineState} {p : Place} (h : Carries s p) :
    branchE.eval s = BitVec.ofNat 64 (branch p) := by
  rw [Log.branchE_eval]
  apply BitVec.eq_of_toNat_eq
  have := pos_lt p
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, pack_toNat h,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  unfold branch
  omega

theorem leaf_word {s : MachineState} {p : Place} (h : Carries s p) :
    ownerE.eval s = BitVec.ofNat 64 (leaf p) := by
  rw [Log.ownerE_eval]
  apply BitVec.eq_of_toNat_eq
  have := pos_lt p
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, pack_toNat h]
  rw [show (1 : ℕ) % 2^64 = 1 by norm_num, show pos p <<< 1 % 2^64 = pos p <<< 1 by
      rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (show 1 < 2^1 by norm_num), Nat.shiftLeft_eq]
  unfold leaf
  omega

/-! ### The log invariant -/

/-- The log at `0x58200` holds the keys of `fs`, oldest first. -/
structure LogInv (fs : History Place) (s : MachineState) : Prop where
  small : (keys fs).length ≤ 26
  count : count s = (keys fs).length
  entries : ∀ i (hi : i < (keys fs).length), (entry s i).toNat = (keys fs)[i]

theorem key_lt (fs : History Place) (k : ℕ) (hk : k ∈ keys fs) : k < 2^38 := by
  rw [mem_keys] at hk
  obtain ⟨⟨q, st⟩, _, he⟩ := hk
  have := pos_lt q
  cases st <;> simp only [entryKey, Option.some.injEq, reduceCtorEq] at he <;>
    first | (subst he; unfold leaf; omega) | (subst he; unfold branch; omega)

theorem found (fs : History Place) (s : MachineState) (inv : LogInv fs s) (k : ℕ) (hk : k < 2^38) :
    (∃ j < count s, entry s j = BitVec.ofNat 64 k) ↔ k ∈ keys fs := by
  constructor
  · rintro ⟨j, hj, e⟩
    rw [inv.count] at hj
    have := inv.entries j hj
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    rw [this]
    exact List.getElem_mem hj
  · intro hk'
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hk'
    refine ⟨j, by rw [inv.count]; exact hj, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [inv.entries j hj, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The log check decides the log part of the exclusion.** -/
theorem hit_iff {fs : History Place} {s : MachineState} {p : Place} (inv : LogInv fs s)
    (h : Carries s p) :
    Hit s ↔ s.getReg .x6 ≠ 0 ∨ branch p ∈ keys fs ∨ leaf p ∈ keys fs := by
  have pb : branch p < 2^38 := by have := pos_lt p; unfold branch; omega
  have pl : leaf p < 2^38 := by have := pos_lt p; unfold leaf; omega
  unfold Hit Hits
  rw [branch_word h, leaf_word h, ← found fs s inv _ pb, ← found fs s inv _ pl]
  constructor
  · rintro (z | ⟨j, hj, e | e⟩)
    · exact Or.inl z
    · exact Or.inr (Or.inl ⟨j, hj, e⟩)
    · exact Or.inr (Or.inr ⟨j, hj, e⟩)
  · rintro (z | ⟨j, hj, e⟩ | ⟨j, hj, e⟩)
    · exact Or.inl z
    · exact Or.inr ⟨j, hj, Or.inl e⟩
    · exact Or.inr ⟨j, hj, Or.inr e⟩

theorem small_count {fs : History Place} {s : MachineState} (inv : LogInv fs s) :
    count s < 2^20 := by
  have := inv.small; rw [inv.count]; omega

theorem kindOf_skip (fs : History Place) (p : Place) :
    Uniform2752.PhysSelect.kindOf fs p = .skip ↔ Uniform2752.PhysSelect.excluded fs p := by
  unfold Uniform2752.PhysSelect.kindOf
  by_cases e : Uniform2752.PhysSelect.excluded fs p
  · simp [e]
  · rw [if_neg e]
    constructor
    · intro h
      split at h <;> exact absurd h (by simp)
    · intro h; exact absurd h e

/-- **Replay (g)**: the redesign run from `0x13bc` skips exactly the excluded places. -/
theorem replay {fs : History Place} {s : MachineState} {p : Place} (hp : s.pc = 0x13bc#64)
    (inv : LogInv fs s) (h : Carries s p) (bit : s.getReg .x6 ≠ 0 ↔ blocked fs p) :
    ∃ t k, Steps image s k k t ∧ k ≤ 177 ∧
      ((Uniform2752.PhysSelect.kindOf fs p = .skip ∧ t.pc = 0x1220#64) ∨
        (Uniform2752.PhysSelect.kindOf fs p ≠ .skip ∧ t.pc = 0x13c0#64)) ∧
      ShrincsGolfCandidate.S2795.Machine.Base.RegsPreserved Log.clob s t ∧ t.mem = s.mem ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨u, st1, p1, r1, m1, g1⟩ := Log.to_check s hp
  have invu : LogInv fs u := ⟨inv.small, by unfold count; rw [g1]; exact inv.count,
    fun i hi => by unfold entry; rw [g1]; exact inv.entries i hi⟩
  have hu : Carries u p := ⟨by rw [r1]; exact h.d, by rw [r1]; exact h.c, by rw [r1]; exact h.b,
    by rw [g1]; exact h.a⟩
  obtain ⟨t, k, st, kb, pc, r, mm, g⟩ := Log.check u p1 (small_count invu)
  have dec : Hit u ↔ Uniform2752.PhysSelect.kindOf fs p = .skip := by
    rw [hit_iff invu hu, kindOf_skip, excluded_iff, r1, bit]
  refine ⟨t, 1 + k, (st1.trans st).of_eq rfl rfl, ?_, ?_, fun q hq => by rw [r q hq, r1],
    mm.trans m1, fun a => (g a).trans (g1 a)⟩
  · have := invu.small; have := invu.count; omega
  · rw [pc]
    by_cases e : Hit u
    · exact Or.inl ⟨dec.mp e, if_pos e⟩
    · exact Or.inr ⟨fun h => e (dec.mpr h), if_neg e⟩

#print axioms kindOf_skip
#print axioms replay
#print axioms branch_eq
#print axioms leaf_eq
#print axioms excluded_iff
#print axioms branch_word
#print axioms leaf_word
#print axioms hit_iff

end Alias29.U2752.SignerLog.Keys
