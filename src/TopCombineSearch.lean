import TopCombineRows

namespace Alias29.U2752.TopCombine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

section
variable {im : Image} {base : Word} {s t u : MachineState} {m n i j : Nat}

def addr (p : Word) (i : Nat) := p + BitVec.ofNat 64 (4*i)
def ptr (s : MachineState) (p : Word) := read s (p + 0)

theorem addr.zero (p : Word) : addr p 0 = p := by rw [addr, Nat.mul_zero, BitVec.add_zero]

theorem addr.inc (p : Word) (i : Nat) : addr p (i+1) = addr p i + 4 := by
  rw [addr, addr, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]; rfl

/-- Half-open list range. Each pointer names a readable 32-byte record. -/
structure Range (s : MachineState) (p q : Word) (n : Nat) : Prop where
  space : span p (4*n)
  last : q.toNat = p.toNat + 4*n
  records : ∀ j < n, span (ptr s (addr p j)) 32

variable {p q : Word}
theorem Range.position (h : Range s p q n) (hi : i ≤ n) :
    (addr p i).toNat = p.toNat + 4*i := by
  have bound := h.space.2
  unfold MEMORY_BYTES at bound
  rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4*i < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem Range.live (h : Range s p q n) (hi : i < n) :
    (addr p i).ult q = true ∧ span (addr p i) 4 := by
  obtain ⟨align, bound⟩ := h.space
  unfold MEMORY_BYTES at bound
  simp only [BitVec.ult, decide_eq_true_eq, span, MEMORY_BYTES, h.position hi.le, h.last]
  omega

theorem Range.done (h : Range s p q n) : (addr p n).ult q = false := by
  simp [BitVec.ult, h.position le_rfl, h.last]

def rightStart (s : MachineState) := read s (s.getReg .x28 + 112)
def rightEnd (s : MachineState) := read s (s.getReg .x28 + 116)
def lp (s : MachineState) (i : Nat) := addr (s.getReg .x29) i
def rp (s : MachineState) (j : Nat) := addr (rightStart s) j

structure Lists (s : MachineState) (m n : Nat) : Prop where
  kids : span (s.getReg .x28) 128
  left : Range s (s.getReg .x29) (s.getReg .x30) m
  right : Range s (rightStart s) (rightEnd s) n

def Match (s : MachineState) (i j : Nat) :=
  read s (ptr s (lp s i) + 24) = read s (ptr s (rp s j) + 24)

structure AtPair (s t : MachineState) (i j : Nat) : Prop extends Outer s t where
  left : t.getReg .x29 = lp s i
  right : t.getReg .x31 = rp s j

theorem column (c : Code im base) (pc : u.pc = loc base 324)
    (h : Lists s m n) (hi : i < m) (hj : j < n) (a : AtPair s u i j) :
    ∃ t, Steps im u 8 8 t ∧ AtPair s t i (j+1) ∧
      t.getReg .x17 = ptr s (lp s i) ∧ t.getReg .x18 = ptr s (rp s j) ∧
      ((Match s i j ∧ t.pc = loc base 332) ∨ (¬ Match s i j ∧ t.pc = loc base 324)) := by
  have l : pointed u .x29 = ptr s (lp s i) := by rw [pointed, a.left, a.read]; rfl
  have r : pointed u .x31 = ptr s (rp s j) := by rw [pointed, a.right, a.read]; rfl
  have more : rightMore u = true := by
    rw [rightMore, a.right, a.kids, a.read]; exact (h.right.live hj).1
  have ok : Valid u :=
    ⟨by rw [a.left]; exact (h.left.live hi).2, by rw [a.right]; exact (h.right.live hj).2,
     by rw [l]; exact h.left.records i hi, by rw [r]; exact h.right.records j hj⟩
  obtain ⟨t, st, here, same, inc, left, right⟩ :=
    compare c pc (by rw [a.kids]; exact h.kids) more ok
  refine ⟨t, st, ⟨a.toOuter.trans same.toOuter, same.left.trans a.left, ?_⟩,
    left.trans l, right.trans r, ?_⟩
  · rw [inc, a.right, rp, rp, addr.inc]
  · rw [label, label, l, r, a.read, a.read] at here
    unfold Match
    split at here
    · rename_i diff
      exact .inr ⟨bne_iff_ne.mp diff, here⟩
    · rename_i eq
      exact .inl ⟨by by_contra ne; exact eq (bne_iff_ne.mpr ne), here⟩

/-- From left_out, reset the right cursor and skip j unequal labels. -/
theorem columns (c : Code im base) (pc : u.pc = loc base 322)
    (h : Lists s m n) (hi : i < m) (hj : j ≤ n)
    (a : Outer s u) (pos : u.getReg .x29 = lp s i)
    (no : ∀ k < j, ¬ Match s i k) :
    ∃ t, Steps im u (2+8*j) (2+8*j) t ∧ t.pc = loc base 324 ∧ AtPair s t i j := by
  induction j with
  | zero =>
    obtain ⟨t, run, here, same, left, right⟩ :=
      begin_right c pc (by rw [leftMore, pos, a.limit]; exact (h.left.live hi).1)
        (by rw [a.kids]; exact h.kids)
    refine ⟨t, run, here, a.trans same, left.trans pos, ?_⟩
    rw [right, a.kids, a.read, rp, addr.zero]; rfl
  | succ j ih =>
    obtain ⟨v, st, here, pair⟩ := ih (by omega) (fun k hk => no k (by omega))
    obtain ⟨t, run, next, _, _, dest⟩ := column c here h hi hj pair
    have target := (dest.resolve_left (fun x => no j (by omega) x.1)).2
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨t, st.trans run, target, next⟩

def NoRows (s : MachineState) (i n : Nat) := ∀ j < i, ∀ k < n, ¬ Match s j k

theorem rows (c : Code im base) (pc : s.pc = loc base 322)
    (h : Lists s m n) (hi : i ≤ m) (no : NoRows s i n) :
    ∃ t, Steps im s ((8*n+6)*i) ((8*n+6)*i) t ∧ t.pc = loc base 322 ∧ Outer s t ∧
      t.getReg .x29 = lp s i := by
  induction i with
  | zero =>
    refine ⟨s, .refl _, pc, ⟨⟨.refl _ _, rfl⟩,rfl,rfl,rfl⟩, ?_⟩
    rw [lp, addr.zero]
  | succ i ih =>
    obtain ⟨u, st, here, same, pos⟩ := ih (by omega) (fun k hk => no k (by omega))
    obtain ⟨v, walk, next, pair⟩ := columns c here h hi le_rfl same pos (no i (by omega))
    have done : rightMore v = false := by
      rw [rightMore, pair.right, pair.kids, pair.read]
      exact h.right.done
    obtain ⟨t, exit, back, keep, inc⟩ := end_right c next (by rw [pair.kids]; exact h.kids) done
    rw [Nat.mul_succ]
    have cost : 2+8*n+4 = 8*n+6 := by omega
    refine ⟨t, st.trans ((walk.trans exit).of_eq cost cost), back, pair.toOuter.trans keep, ?_⟩
    rw [inc, pair.left, lp, lp, addr.inc]
end

variable {im : Image} {base : Word} {s t u : MachineState} {m n i j : Nat}

structure First (s : MachineState) (m n i j : Nat) : Prop where
  left : i < m
  right : j < n
  rows : NoRows s i n
  cols : ∀ k < j, ¬ Match s i k
  hit : Match s i j

theorem choose (s : MachineState) (m n : Nat) :
    NoRows s m n ∨ ∃ i j, First s m n i j := by
  classical
  by_cases hit : ∃ i < m, ∃ j < n, Match s i j
  · obtain ⟨hi, pair⟩ := Nat.find_spec hit
    obtain ⟨hj, eq⟩ := Nat.find_spec pair
    right
    exact ⟨_, _, hi, hj,
      fun i h j k e => Nat.find_min hit h ⟨lt_trans h hi, j, k, e⟩,
      fun j h e => Nat.find_min pair h ⟨lt_trans h hj, e⟩, eq⟩
  · exact .inl (fun i hi j hj e => hit ⟨i, hi, j, hj, e⟩)

def pairCost (n i j : Nat) := (8*n+6)*i + (2+8*j) + 8

theorem search (c : Code im base) (pc : s.pc = loc base 322) (h : Lists s m n) :
    ∃ t k, Steps im s k k t ∧ k ≤ (8*n+6)*m+1 ∧ Outer s t ∧
      ((NoRows s m n ∧ k = (8*n+6)*m+1 ∧ t.pc = loc base 351 ∧ t.getReg .x29 = lp s m) ∨
       ∃ i j, First s m n i j ∧ k = pairCost n i j ∧ t.pc = loc base 332 ∧
         t.getReg .x29 = lp s i ∧ t.getReg .x31 = rp s (j+1) ∧
         t.getReg .x17 = ptr s (lp s i) ∧ t.getReg .x18 = ptr s (rp s j)) := by
  rcases choose s m n with none | ⟨i,j,hit⟩
  · obtain ⟨u, st, here, a, pos⟩ := rows c pc h le_rfl none
    have done : leftMore u = false := by
      rw [leftMore, pos, a.limit]
      exact h.left.done
    exact ⟨_, _, st.trans (end_left c here done), le_rfl, ⟨⟨a.regs,a.mem⟩,a.mode,a.kids,a.limit⟩,
      .inl ⟨none, rfl, rfl, pos⟩⟩
  · obtain ⟨u, st, here, a, pos⟩ := rows c pc h hit.left.le hit.rows
    obtain ⟨v, walk, next, pair⟩ := columns c here h hit.left hit.right.le a pos hit.cols
    obtain ⟨t, run, b, l, r, dest⟩ := column c next h hit.left hit.right pair
    have target := (dest.resolve_right (fun x => x.1 hit.hit)).2
    have bound := Nat.mul_le_mul_left (8*n+6) (show i+1 ≤ m from hit.left)
    rw [Nat.mul_succ] at bound
    have hj := hit.right
    exact ⟨t, _, (st.trans walk).trans run, by omega, b.toOuter,
      .inr ⟨i, j, hit, rfl, target, b.left, b.right, l, r⟩⟩

end Alias29.U2752.TopCombine
