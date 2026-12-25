import CarryGateBranch

/-! Connect the RV64 gate to `Uniform2752.CountScreen.Draw.decode`.
The input is the corrected quotient and two rank words. The gate
preserves both words. The mathematical view uses `unrank` to describe
what they denote, without assigning it any instructions or cycles. -/

namespace Alias29.U2752.CarryGate.Ports
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen (newCT newNX layer allDraws selectedDraws unrank)
open Uniform2752.CountScreen.Draw

variable (r : Ports) {im : Image} {s u : MachineState} {l : ℕ}

def index (s : MachineState) := (s.getReg r.hi).toNat * 2^64 + (s.getReg r.lo).toNat

structure Input (l : ℕ) (x : BitVec 144) (s : MachineState) : Prop where
  q : s.getReg r.q = (divide l x).1
  rank : r.index s = (divide l x).2.toNat

structure Code (l : ℕ) (im : Image) (s : MachineState) : Prop where
  load : r.SetupCode l im s
  test : r.TestCode im (r.setup l s)

def view (l : ℕ) (u : MachineState) : Entry l :=
  ⟨(u.getReg r.carry).toNat, r.index u, unrank (layer l) (r.index u)⟩

def after (l : ℕ) (s : MachineState) := r.finish (r.setup l s)

structure Result (l : ℕ) (x : BitVec 144) (im : Image) (s u : MachineState) : Prop where
  path : Steps im s (if x.toNat < cutoff l then 8 else 6)
    (if x.toNat < cutoff l then 14 else 9) u
  exit : u.pc = s.pc +
    (if (decode l x).any (fun v => v.carry == (s.getReg r.want).toNat) then 32 else 36)
  entry : decode l x = if x.toNat < cutoff l then some (r.view l u) else none
  mem : ∀ p, u.getMem p = s.getMem p
  regs : ∀ i, i ≠ r.carry → i ≠ r.count → i ≠ r.limit → u.getReg i = s.getReg i

theorem run (hl : l < 4) (x : BitVec 144) (input : r.Input l x s) (code : r.Code l im s) :
    r.Result l x im s (r.after l s) := by
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨_, _, _, _, qc, ql, _⟩, ⟨_, _, la, lc, ll, _⟩, ⟨_, ha, hc, hl', _⟩,
    ⟨_, wc, wl, _⟩, _⟩ := nd
  obtain ⟨start, pc, ct, limit, mem, regs⟩ := r.load hl code.load
  obtain ⟨stop, pc', carry, mem', regs'⟩ := r.test code.test
  obtain ⟨n, _, _, _, c, _⟩ := widths l hl
  obtain ⟨q, rank⟩ := divide_eq hl x
  have quot : ((r.setup l s).getReg r.q).toNat = x.toNat / newNX l := by
    rw [regs _ qc ql, input.q, q]
  have below : ((r.setup l s).getReg r.q).toNat < ((r.setup l s).getReg r.limit).toNat ↔
      x.toNat < cutoff l := by rw [quot, limit, Nat.div_lt_iff_lt_mul n, cutoff]
  have nz : (r.setup l s).getReg r.count ≠ 0 := by
    intro z
    rw [z, show (0 : Word).toNat = 0 from rfl] at ct
    omega
  have rem : (r.rem (r.setup l s)).toNat = x.toNat / newNX l % newCT l := by
    rw [Ports.rem, rv64_remu, if_neg (by simpa), BitVec.toNat_umod, quot, ct]
  have matchCarry : r.rem (r.setup l s) = (r.setup l s).getReg r.want ↔
      x.toNat / newNX l % newCT l = (s.getReg r.want).toNat := by
    rw [← BitVec.toNat_inj, rem, regs _ wc wl]
  have idx : r.index (r.after l s) = x.toNat % newNX l := by
    rw [after, index, regs' _ ha, regs' _ la, regs _ hc hl', regs _ lc ll]
    exact input.rank.trans rank
  simp only [below, matchCarry, pc] at stop pc' carry
  refine ⟨?_, ?_, ?_, fun p => (mem' p).trans (mem p),
    fun i ia ic il => (regs' i ia).trans (regs i ic il)⟩
  · exact (start.trans stop).of_eq (by split <;> rfl) (by split <;> rfl)
  · rw [after, pc', decode_eq hl, BitVec.add_assoc]
    by_cases h : x.toNat < cutoff l
    · simp only [h, if_true, true_and, Option.any_some, beq_iff_eq]
      split <;> rfl
    · simp only [h, if_false, false_and, Option.any_none, Bool.false_eq_true]
      rfl
  · rw [decode_eq hl]
    split
    · rename_i h
      rw [if_pos h] at carry
      rw [view, idx, after, carry, rem]
    · rfl

private theorem distinct (p : Word) : p + 36 ≠ p + 32 := by
  intro h
  have e : (36 : Word) = 32 := by simpa using congrArg (· - p) h
  exact (by decide : (36 : Word) ≠ 32) e

variable {r} {a : BitVec 256}

/-- The fall-through PC is exactly the unscreened offer decision. -/
theorem Result.offer (h : r.Result l (read a) im s u) (hl : l < 4) :
    u.pc = s.pc + 32 ↔ a.toNat % 2^144 ∈
      allDraws (layer l) (newCT l) (s.getReg r.want).toNat := by
  rw [← offer_iff hl, accept, h.exit]
  simp only [Bool.and_true]
  split <;> rename_i e
  · exact ⟨fun _ => e, fun _ => rfl⟩
  · exact ⟨fun bad => (distinct s.pc bad).elim, fun good => (e good).elim⟩

theorem Result.invalid (h : r.Result l (read a) im s u) (hl : l < 4)
    (bad : newCT l ≤ (s.getReg r.want).toNat) : u.pc = s.pc + 36 := by
  have e := invalid_carry hl bad (fun _ => true) a
  simp only [accept, Bool.and_true] at e
  rw [h.exit, e]
  rfl

/-- A separate test of the decoded word would impose the strict screen. -/
theorem Result.selected (h : r.Result l (read a) im s u) (hl : l < 4) :
    u.pc = s.pc + 32 ∧ (layer l).Screened (r.view l u).word ↔
      a.toNat % 2^144 ∈ selectedDraws (layer l) (newCT l) (s.getReg r.want).toNat := by
  rw [h.offer hl, ← offer_iff hl, ← selected_iff hl, accept, accept, h.entry]
  split <;> simp

#print axioms run
#print axioms Result.offer
#print axioms Result.invalid
#print axioms Result.selected
end Alias29.U2752.CarryGate.Ports
