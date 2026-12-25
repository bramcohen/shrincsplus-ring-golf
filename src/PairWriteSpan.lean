import PairWriteSteps

/-! Compose any consecutive group of pair writes. This also supports
extending an existing template prefix when the next tier is ready. -/

namespace Alias29.U2752.PairWrite
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {im : Image} {s t u : MachineState} {tree size p q r : Nat} {xs : Ends}

theorem Frame.join (a : Frame s t p q) (b : Frame t u q r) (pq : p ≤ q) (qr : q ≤ r) :
    Frame s u p r := by
  refine ⟨a.regs.trans b.regs (fun _ h => h) (fun _ h => h), ?_⟩
  intro w keep
  rw [b.mem w (fun j hj hj' => keep j (by omega) hj'),
    a.mem w (fun j hj hj' => keep j hj (by omega))]

theorem Frame.bank (fr : Frame s t p q) (stop : q ≤ 10) (input : Bank s tree xs size)
    (cap : size ≤ 20) : Bank t tree xs size := by
  have keep (i d : Nat) (hi : i < size) (hd : d ≤ 8) :
      t.getMem (src i d) = s.getMem (src i d) := by
    apply fr.mem
    intro j lo hj off member
    have small : off ≤ 64 := by simp [fixed] at member; omega
    rw [Ne, ← BitVec.toNat_inj, src, dst, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    omega
  exact ⟨(fr.regs _ (by decide)).trans input.treeWord,
    fun i h => (keep i 0 h (by decide)).trans (input.lo i h),
    fun i h => (keep i 8 h (by decide)).trans (input.mid i h),
    fun i h => by rw [fr.regs .x24 (by decide)]; exact input.bit i h⟩

theorem Frame.earlier {x y : Node} (fr : Frame s t p q) (stop : q ≤ 10)
    (prior : r < p) (hp : Stored s r tree x y) (ord : p ≤ q) : Stored t r tree x y := by
  intro d hd
  have small : d ≤ 64 := by simp [fixed] at hd; omega
  refine (fr.mem _ ?_).trans (hp d hd)
  intro j lo hi off member
  have bound : off ≤ 64 := by simp [fixed] at member; omega
  rw [Ne, ← BitVec.toNat_inj, dst, dst, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  omega

def bump (pc : Word) (len : Nat) := pc + BitVec.ofNat 64 (4*len)

theorem bump_add (pc : Word) (m n : Nat) :
    bump (bump pc m) n = bump pc (m+n) := by
  simp only [bump, BitVec.add_assoc, bv_ofNat_add, Nat.mul_add]

theorem splitCode {base : Word} {a b : List (BitVec 32)} (hc : CodeAt im base (a ++ b)) :
    CodeAt im base a ∧ CodeAt im (bump base a.length) b := by
  have left := CodeAt.sub hc 0 a.length (by simp)
  have tail := CodeAt.sub hc a.length b.length (by simp)
  rw [Nat.mul_zero, BitVec.add_zero, List.drop_zero, List.take_left] at left
  rw [List.drop_left, List.take_length] at tail
  exact ⟨left, tail⟩

/-- Slot 6 holds the last ordinary endpoint on a 13-endpoint row.
The next slot begins at endpoint 13. -/
def padding (odd : Bool) (p : Nat) := odd && p == 6

def used (odd : Bool) (p : Nat) := 2*p - if odd ∧ 6 < p then 1 else 0

theorem used_next (odd : Bool) (p : Nat) :
    used odd p + takeCount (padding odd p) = used odd (p+1) := by
  cases odd <;> simp [used, takeCount, padding] <;> (try split_ifs) <;> omega

theorem used_mono (odd : Bool) (h : p ≤ q) : used odd p ≤ used odd q := by
  cases odd <;> simp [used] <;> (try split_ifs) <;> omega

def blocks (odd : Bool) : Nat → Nat → List (BitVec 32)
  | _, 0 => []
  | first, count+1 => block (padding odd first) ++ blocks odd (first+1) count

theorem price (odd : Bool) (first count : Nat) :
    (blocks odd first count).length =
      15*count - if odd ∧ first ≤ 6 ∧ 6 < first+count then 2 else 0 := by
  induction count generalizing first with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks, List.length_append, length, ih]
    cases odd <;> simp [fee, padding] <;> (try split_ifs) <;> omega

def Filled (t : MachineState) (tree : Nat) (xs : Ends) (odd : Bool) (p : Nat) :=
  Stored t p tree (xs (used odd p)) (right xs (used odd p) (padding odd p))

structure Span (s t : MachineState) (tree : Nat) (xs : Ends) (odd : Bool) (first count : Nat) : Prop where
  frame : Frame s t first (first+count)
  cursor : Cursor t (used odd (first+count)) (first+count)
  written : ∀ j, first ≤ j → j < first+count → Filled t tree xs odd j
  pc : t.pc = bump s.pc (blocks odd first count).length

variable {odd : Bool} {first count : Nat}

/-- All ordinary execution, including the advances through a padded
slot. No term for a missing source limb occurs in the input hypotheses. -/
theorem span (hc : CodeAt im s.pc (blocks odd first count))
    (input : Bank s tree xs size) (cap : size ≤ 20) (limit : first+count ≤ 10)
    (enough : used odd (first+count) ≤ size) (cur : Cursor s (used odd first) first) :
    ∃ t, let len := (blocks odd first count).length
         Steps im s len len t ∧ Span s t tree xs odd first count := by
  induction count generalizing first s with
  | zero =>
    refine ⟨s, .refl _, ⟨⟨.refl _ _, fun _ _ => rfl⟩, cur, ?_, ?_⟩⟩
    · intro j lo hi
      omega
    · simp [bump, blocks]
  | succ n ih =>
    rw [blocks] at hc
    obtain ⟨body, tail⟩ := splitCode hc
    have le : used odd first + takeCount (padding odd first) ≤ size := by
      rw [used_next]
      exact (used_mono odd (by omega : first+1 ≤ first+(n+1))).trans enough
    have bound : used odd first < 20 := by unfold takeCount at le; split at le <;> omega
    have hp : first < 10 := by omega
    let u := written s (padding odd first)
    have step := steps body bound hp cur
    have fr := frame input cur le
    have cursor : Cursor u (used odd (first+1)) (first+1) :=
      used_next odd first ▸ next cur (padding odd first)
    have pc : u.pc = bump s.pc (block (padding odd first)).length := by rw [length]; rfl
    rw [← pc] at tail
    obtain ⟨v, rest, out⟩ := ih tail (fr.bank (by omega) input cap) (by omega)
      (by rwa [show first+1+n = first+(n+1) by omega]) cursor
    refine ⟨v, ?_, ?_⟩
    · rw [blocks, List.length_append, length]
      exact step.trans rest
    · rw [show first+(n+1) = first+1+n by omega] at limit
      have eq : first+1+n = first+(n+1) := by omega
      refine ⟨eq ▸ fr.join out.frame (by omega) (by omega), eq ▸ out.cursor, ?_, ?_⟩
      · intro j lo hi
        by_cases hj : j = first
        · subst j
          exact out.frame.earlier limit (by omega) (stored input cur hp le) (by omega)
        · exact out.written j (by omega) (by omega)
      · rw [out.pc, pc, bump_add, blocks, List.length_append]

#print axioms Frame.join
#print axioms Frame.bank
#print axioms Frame.earlier
#print axioms price
#print axioms span
end Alias29.U2752.PairWrite
