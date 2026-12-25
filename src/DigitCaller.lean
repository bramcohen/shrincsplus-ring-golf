import DigitCallerRows

/-! §3.4. Execution, readback and exact charge of the descriptor-driven
half-decoder. The image supplies the 22 words, descriptors and tables.
The caller supplies the half sum and a valid half rank in x13 and x10,
the cursors and count in x19–x21, and the return address in x1. -/

namespace Alias29.U2752.DigitCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Rank Uniform2752.Rank.WordScan
open Uniform2752.CountScreen (layer newV geometry)
open Uniform2753.CountScreen (Digits)
set_option autoImplicit false

variable {im : Image} {s t : MachineState} {pc : Word} {desc out n : Nat}
  {w : Digits n} {v r : W}

structure Returned (s t : MachineState) (desc out : Nat) (w : Digits n) (v r : W) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  cursors : Cursors t (desc+16*n) (out+8*n) 0
  regs : RegsPreserved clobber s t
  frame : Frame s t out n
  sum : t.getReg .x13 = 0
  rank : t.getReg .x10 = 0
  digits : ∀ i : Fin n, t.getMem (BitVec.ofNat 64 (out + 8*i.val)) = (build w).run v r i

private theorem loop (hc : CodeAt im pc code) (here : s.pc = loopPC pc n)
    (aligned : out % 8 = 0) (fits : out + 8*n ≤ MEMORY_BYTES)
    (rows : Rows s out n desc w) (cur : Cursors s desc out n)
    (sum : s.getReg .x13 = v) (rank : s.getReg .x10 = r)
    (h : Fits w) (small : v.toNat < 436) (valid : r.toNat < (words w v.toNat).card) :
    let c := 1 + 15*n + 7*v.toNat
    ∃ t, Steps im s c c t ∧ Returned s t desc out w v r := by
  induction n generalizing s desc out v r with
  | zero =>
    obtain ⟨mem, back⟩ := half_spec w v.toNat r.toNat valid
    have total := (mem_words.mp mem).2
    have zero : v.toNat = 0 := by simpa using total.symm
    have last : r.toNat = 0 := by rw [← back, rankHalf]
    have ret := Steps.of_ret hc 21 rfl s here
    rw [zero]
    refine ⟨_, ret, ⟨rfl, ⟨cur.source, cur.target, cur.count⟩,
      (fun _ _ => rfl), (fun _ _ => rfl), ?_, ?_, fun i => Fin.elim0 i⟩⟩
    · exact sum.trans (BitVec.eq_of_toNat_eq zero)
    · exact rank.trans (BitVec.eq_of_toNat_eq last)
  | succ n ih =>
    obtain ⟨u, steps, tr, tail⟩ :=
      turn hc here aligned (by omega) rows cur sum rank h small valid
    obtain ⟨t, rest, done⟩ := ih tr.next (by omega) (by omega)
      tail tr.cursors rfl rfl h.tail tr.small tr.valid
    have cost : price ((build w).run v r 0) + (1 + 15*n + 7*(u.getReg .x13).toNat) =
        1 + 15*(n+1) + 7*v.toNat := by
      have := tr.total
      unfold price
      omega
    refine ⟨t, (steps.trans rest).of_eq cost cost,
      ⟨?_, ?_, tr.regs.trans done.regs (fun _ h => h) (fun _ h => h), ?_,
        done.sum, done.rank, ?_⟩⟩
    · rw [done.pc, tr.regs .x1 (by decide)]
    · rw [show desc + 16*(n+1) = desc+16+16*n by omega,
        show out + 8*(n+1) = out+8+8*n by omega]
      exact done.cursors
    · intro p hp
      exact (done.frame p (by omega)).trans (tr.frame p (by omega))
    · intro i
      cases i using Fin.cases with
      | zero =>
        change t.getMem (BitVec.ofNat 64 out) = _
        refine (done.frame _ (Or.inl ?_)).trans tr.stored
        unfold MEMORY_BYTES at fits
        rw [bv_ofNat_toNat_of_lt (by omega)]
        omega
      | succ i =>
        rw [show out + 8*i.succ.val = out+8+8*i.val by rw [Fin.val_succ]; omega, done.digits, tr.digits]

/-- Include the initial count check and the return. -/
def cost (n total : Nat) := 2 + 15*n + 7*total

theorem run (hc : CodeAt im s.pc code)
    (aligned : out % 8 = 0) (fits : out + 8*n ≤ MEMORY_BYTES)
    (rows : Rows s out n desc w) (cur : Cursors s desc out n)
    (sum : s.getReg .x13 = v) (rank : s.getReg .x10 = r)
    (h : Fits w) (small : v.toNat < 436) (valid : r.toNat < (words w v.toNat).card) :
    let c := cost n v.toNat
    ∃ t, Steps im s c c t ∧ Returned s t desc out w v r := by
  have start := enter hc (by have := h.length; omega) cur.count
  obtain ⟨t, rest, done⟩ := loop (s := s.setPC (loopPC s.pc n))
    hc rfl aligned fits (rows.keep (fun _ _ => rfl) le_rfl le_rfl)
    ⟨cur.source, cur.target, cur.count⟩ sum rank h small valid
  refine ⟨t, (start.trans rest).of_eq ?_ ?_,
    ⟨done.pc, done.cursors, done.regs, done.frame, done.sum, done.rank, done.digits⟩⟩
  all_goals unfold cost; omega

/-- The stored words, read back as naturals, are exactly the specified
half-decoding for the original sum and rank. -/
theorem Returned.readback (ret : Returned s t desc out w v r)
    (h : Fits w) (small : v.toNat < 436) (valid : r.toNat < (words w v.toNat).card)
    (i : Fin n) :
    (t.getMem (BitVec.ofNat 64 (out + 8*i.val))).toNat = half w v.toNat r.toNat i := by
  rw [ret.digits, ← half_ok h v r small valid]
  rfl

/-- For any split of the layer length and digit sum. Includes both
calls from entry through RET. Excludes split selection, division,
preparing the calls and transferring control to them. -/
theorem layer_cost (l : Fin 4) {m n a b : Nat}
    (len : m+n = (layer l.val).plain + 9) (total : a+b = newV l.val) :
    cost m a + cost n b = [3364,3106,3357,3113].getD l.val 0 := by
  rw [geometry.2.1 _ l.isLt] at len
  unfold cost
  rw [show 2 + 15*m + 7*a + (2 + 15*n + 7*b) = 4 + 15*(m+n) + 7*(a+b) by omega,
    len, total]
  fin_cases l <;> rfl

#print axioms run
#print axioms Returned.readback
#print axioms layer_cost
end Alias29.U2752.DigitCaller
