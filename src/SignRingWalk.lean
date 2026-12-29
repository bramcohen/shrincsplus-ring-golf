import SignRingCopy

/-! Bounds, exact contents and the memory frame for both row-2 copy loops. -/
namespace Alias29.U2752.Signer.Scan.Row2
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def src (a i : Nat) := word (a + 32*i)

def dst : Mode → Nat → Word
  | .siblings, i => word (0x70060 + 24*i)
  | .labels, i => word (0x44000 + 32*i)

def Input (a n : Nat) : Mode → Prop
  | .siblings => a = 8288 ∧ n = 44
  | .labels => 0x80000 ≤ a ∧ a % 8 = 0 ∧ a + 32*n ≤ 2^24 ∧ n ≤ 512

variable {m : Mode} {a n i j : Nat} {k d p : Word} {s t : MachineState}

theorem Lane.bounds (h : Lane k) : k.toNat ≤ 16 ∧ k.toNat % 8 = 0 := by
  rcases h with rfl|rfl|rfl <;> decide

theorem Input.cap (h : Input a n m) : n ≤ 512 := by
  cases m <;> unfold Input at h <;> omega

theorem Input.bounds (h : Input a n m) : a + 32*n ≤ 2^24 ∧ a % 8 = 0 := by
  cases m <;> unfold Input at h <;> omega

private theorem plus_nat {b : Nat} (hb : b ≤ 2^24) (hk : Lane k) :
    (word b + k).toNat = b + k.toNat := by
  have := hk.bounds
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem src_nat (h : Input a n m) (hi : i < n) (hk : Lane k) :
    (src a i + k).toNat = a + 32*i + k.toNat := by
  have := h.bounds
  exact plus_nat (by omega) hk

theorem dst_nat (hi : i < 512) (hk : Lane k) :
    (dst m i + k).toNat = (match m with
      | .siblings => 0x70060 + 24*i
      | .labels => 0x44000 + 32*i) + k.toNat := by
  cases m <;> exact plus_nat (by omega) hk

theorem separate (h : Input a n m) (hi : i < n) (hj : j < n) (hk : Lane k) (hd : Lane d) :
    src a i + k ≠ dst m j + d := by
  intro eq
  have c := h.cap
  have lt := congrArg BitVec.toNat eq
  rw [src_nat h hi hk, dst_nat (by omega) hd] at lt
  have := hk.bounds
  have := hd.bounds
  cases m <;> unfold Input at h <;> simp only at lt <;> omega

theorem distinct (hi : i < 512) (hj : j < 512) (ne : i ≠ j) (hk : Lane k) (hd : Lane d) :
    dst m i + k ≠ dst m j + d := by
  intro eq
  have lt := congrArg BitVec.toNat eq
  rw [dst_nat hi hk, dst_nat hj hd] at lt
  have := hk.bounds
  have := hd.bounds
  cases m <;> simp only at lt <;> omega

theorem safe (h : Input a n m) (hi : i < n) : Safe (src a i) (dst m i) := by
  have cap := h.cap
  have bs := h.bounds
  refine ⟨?_, ?_, fun _ _ hk hd => separate h hi hi hk hd⟩
  · intro k hk
    have := hk.bounds
    simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
      src_nat h hi hk]
    omega
  · intro k hk
    have := hk.bounds
    simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
      dst_nat (by omega : i < 512) hk]
    cases m <;> simp only <;> omega

structure Cursor (m : Mode) (a n i : Nat) (s : MachineState) : Prop where
  pc : s.pc = if i < n then loopPC m else endPC m
  read : s.getReg (srcReg m) = src a i
  write : s.getReg (dstReg m) = dst m i
  count : s.getReg (countReg m) = word (n-i)

private theorem decrement (hi : i < n) :
    word (n-i) + 0xffffffffffffffff = word (n-(i+1)) := by
  rw [show n-i = n-(i+1)+1 by omega, word, BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 1 + 0xffffffffffffffff = 0#64 from rfl, BitVec.add_zero]
  rfl

theorem Turn.advance (h : Input a n m) (cur : Cursor m a n i s) (hi : i < n)
    (r : Turn m s t) : Cursor m a n (i+1) t := by
  have cnt := r.count.trans ((congrArg (· + 0xffffffffffffffff) cur.count).trans (decrement hi))
  refine ⟨?_, ?_, ?_, cnt⟩
  · have cap := h.cap
    have flag : (word (n-(i+1)) != 0) = true ↔ i+1 < n := by
      rw [bne_iff_ne, Ne, ← BitVec.toNat_inj, word, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n-(i+1) < 2^64), show (0 : Word).toNat = 0 from rfl]
      omega
    simp only [r.pc, cnt, flag]
  · rw [r.src, cur.read, Row2.src, Row2.src, Nat.mul_add, ← Nat.add_assoc]
    simp only [word, BitVec.ofNat_add]
    rfl
  · rw [r.dst, cur.write]
    cases m <;> simp only [Row2.dst, stride] <;>
      rw [Nat.mul_add, ← Nat.add_assoc] <;> simp only [word, BitVec.ofNat_add]

/-- Exact values and all untouched words, including padding in the label records. -/
structure Copied (m : Mode) (a i n : Nat) (s t : MachineState) : Prop where
  regs : RegsPreserved (clobber m) s t
  value : ∀ j, i ≤ j → j < n → ∀ k, Lane k → t.getMem (dst m j + k) = s.getMem (src a j + k)
  other : ∀ p, (∀ j, i ≤ j → j < n → ∀ k, Lane k → p ≠ dst m j + k) → t.getMem p = s.getMem p

theorem walk_at {im : Image} (block : Installed im)
    (left : Nat) (h : Input a n m) (eq : i + left = n) (cur : Cursor m a n i s) :
    ∃ t, Steps im s (10*left) (10*left) t ∧ Cursor m a n n t ∧ Copied m a i n s t := by
  induction left generalizing s i with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    exact ⟨_, .refl s, cur, fun _ _ => rfl, fun _ _ _ => False.elim (by omega), fun _ _ => rfl⟩
  | succ left ih =>
    have hi : i < n := by omega
    have cap := h.cap
    obtain ⟨u, step, r⟩ := turn_at block (cur.pc.trans (if_pos hi))
      (by rw [cur.read, cur.write]; exact safe h hi)
    obtain ⟨v, path, last, out⟩ := ih (i := i+1) (by omega) (r.advance h cur hi)
    refine ⟨_, (step.trans path).of_eq (by omega) (by omega), last,
      fun x hx => (out.regs x hx).trans (r.regs x hx), ?_, ?_⟩
    · intro j lo hj k hk
      by_cases same : j = i
      · subst j
        rw [out.other, r.mem, cur.read, cur.write, copy_here _ _ _ hk]
        intro q l hq d hd
        exact distinct (by omega) (by omega) (by omega) hk hd
      · rw [out.value j (by omega) hj k hk, r.mem, cur.read, cur.write]
        exact copy_other _ _ _ _ (fun _ hd => separate h hj hi hk hd)
    · intro p hp
      rw [out.other p (fun j l => hp j (by omega)), r.mem, cur.read, cur.write]
      exact copy_other _ _ _ _ (hp i le_rfl hi)

theorem walk (left : Nat) (h : Input a n m) (eq : i + left = n) (cur : Cursor m a n i s) :
    ∃ t, Steps image s (10*left) (10*left) t ∧ Cursor m a n n t ∧ Copied m a i n s t :=
  walk_at code_at left h eq cur

#print axioms safe
#print axioms walk
end Alias29.U2752.Signer.Scan.Row2
