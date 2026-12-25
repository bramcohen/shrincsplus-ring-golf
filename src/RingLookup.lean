import RingLookupSteps

/-! The first usable pair and the exact cost of scanning the supplied
labels. Producing the table and bounding its size remain separate. -/

namespace Alias29.Images.Ring.Exit.Lookup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

variable {A B : Type} {im : Image} {pc : Word} {s t : MachineState} {p : Nat}

abbrev Labels (A : Type) := A → Word × Word

def agree (f : Labels A) (a : A) := (f a).1 == (f a).2

def answer (f : Labels A) (xs : List A) := xs.find? (agree f)

def cost (f : Labels A) (xs : List A) :=
  7 * xs.findIdx (agree f) + if (answer f xs).isSome then 5 else 1

/-- One pair of labels per row, already in search order. -/
def Rows (f : Labels A) (mem : Word → Word) (p : Nat) : List A → Prop
  | [] => True
  | x :: xs => mem (BitVec.ofNat 64 p) = (f x).1 ∧
      mem (BitVec.ofNat 64 (p+8)) = (f x).2 ∧ Rows f mem (p+16) xs

structure Input (f : Labels A) (p : Nat) (xs : List A) (s : MachineState) : Prop where
  ptr : s.getReg .x10 = BitVec.ofNat 64 p
  count : s.getReg .x11 = BitVec.ofNat 64 xs.length
  aligned : p % 8 = 0
  room : p + 16 * xs.length ≤ MEMORY_BYTES
  data : Rows f s.mem p xs

structure Result (pc : Word) (f : Labels A) (p : Nat) (xs : List A)
    (s t : MachineState) : Prop where
  pos : t.pc = pc
  mem : t.mem = s.mem
  stack : t.getReg .x2 = s.getReg .x2
  ptr : t.getReg .x10 = BitVec.ofNat 64 (p + 16 * xs.findIdx (agree f))
  flag : t.getReg .x16 = status (answer f xs)

variable {f : Labels A} {xs : List A}

theorem loop (code : CodeAt im pc loopWords) (cur : Cursor pc p xs.length s)
    (aligned : p % 8 = 0) (room : p + 16 * xs.length ≤ MEMORY_BYTES)
    (data : Rows f s.mem p xs) :
    ∃ t, Steps im s (cost f xs) (cost f xs) t ∧ Result (pc+32) f p xs s t := by
  induction xs generalizing s p with
  | nil =>
    exact ⟨_, empty code cur, rfl, rfl, rfl, cur.ptr, cur.clear⟩
  | cons x xs ih =>
    obtain ⟨left, right, rest⟩ := data
    rw [List.length_cons] at room cur
    have first := read code cur aligned room left right
    by_cases eq : (f x).1 = (f x).2
    · obtain ⟨t, yes, pos, mem, stack, ptr, flag⟩ := found code cur.pos eq
      have good : agree f x = true := beq_iff_eq.mpr eq
      have win : answer f (x :: xs) = some x := by simp [answer, good]
      have idx : (x :: xs).findIdx (agree f) = 0 := by simp [List.findIdx_cons, good]
      refine ⟨t, ?_, pos, mem, stack, ?_, ?_⟩
      · rw [cost, win, idx]
        exact first.trans yes
      · rw [idx]
        exact ptr.trans cur.ptr
      · rw [win]
        exact flag
    · obtain ⟨v, no, next, mem, stack⟩ := advance code cur eq
      obtain ⟨t, tail, done⟩ := ih next (by omega) (by omega) (by rw [mem]; exact rest)
      have miss : agree f x = false := by simp [agree, eq]
      have ans : answer f (x :: xs) = answer f xs := by simp [answer, miss]
      have idx : (x :: xs).findIdx (agree f) = xs.findIdx (agree f)+1 := by
        simp [List.findIdx_cons, miss]
      have price : cost f (x :: xs) = 7 + cost f xs := by
        rw [cost, ans, idx, cost]
        omega
      refine ⟨t, ?_, done.pos, done.mem.trans mem, done.stack.trans stack, ?_, ?_⟩
      · rw [price]
        exact (first.trans no).trans tail
      · rw [idx, done.ptr]
        congr 1
        omega
      · rw [ans]
        exact done.flag

/-- Starting x16 can be arbitrary. Count the instruction that clears it. -/
theorem scan (code : CodeAt im s.pc scanWords) (input : Input f p xs s) :
    ∃ t, Steps im s (1 + cost f xs) (1 + cost f xs) t ∧
      Result (s.pc+36) f p xs s t := by
  let v := execInstrBr s (.ADDI .x16 .x0 0)
  have first : Steps im s 1 1 v := .step ((CodeAt.fetch code s rfl).trans rfl) rfl (.refl _)
  have cur : Cursor (s.pc+4) p xs.length v := ⟨rfl, input.ptr, input.count, rfl⟩
  obtain ⟨t, run, done⟩ := loop (CodeAt.tail code) cur input.aligned input.room
    (f := f) input.data
  refine ⟨t, first.trans run, ?_, done.mem, done.stack, done.ptr, done.flag⟩
  rw [done.pos, BitVec.add_assoc]
  rfl

/-- For the low-bit agreement rule of the older pairsP, feed all usable
pairs in row-major order. The pointer identifies the same first pair as
the nested filter. This does not implement the lazy phase or materialize
the child lists. -/
def low (b : Nat) (x : BitVec 129) := BitVec.ofNat 64 (x.toNat % 2^b)

theorem row_major (b : Nat) (fits : b ≤ 64) (l : A → BitVec 129) (r : B → BitVec 129)
    (left : List A) (right : List B) :
    answer (fun z : A × B => (low b (l z.1), low b (r z.2))) (left.product right) =
      (left.flatMap fun x =>
        (right.filter fun y => (l x).toNat % 2^b == (r y).toNat % 2^b).map (x, ·)).head? := by
  have eq (x y : BitVec 129) :
      (low b x == low b y) = (x.toNat % 2^b == y.toNat % 2^b) := by
    have small (n : Nat) : n % 2^b < 2^64 :=
      lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) fits)
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      simpa only [low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small _)] using this
    · intro e
      rw [low, low, e]
  rw [answer, ← List.head?_filter]
  apply congrArg List.head?
  induction left with
  | nil => rfl
  | cons x left ih =>
    have pairs : (x :: left).product right = right.map (x, ·) ++ left.product right :=
      List.product_cons x left right
    rw [pairs, List.flatMap_cons, List.filter_append, List.filter_map, ih]
    simp only [Function.comp_def, agree, eq]

#print axioms loop
#print axioms scan
#print axioms row_major
end Alias29.Images.Ring.Exit.Lookup
