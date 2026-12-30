import SignLogCapSeekPairSite2752

/-! The twin scan of a capped owner frame below the root's children, offsets 133 to 143 of
an owner seek window. The insert helper returns at once to offset 133 when the frame's parent
is not the root, with x16 at the frame start. Each old record is compared with the new
digest (x13, x15): the first equal record and the new record get twin flag 1 and x26 is
set to 1; otherwise the scan reaches x8, the new record, and changes nothing. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Signer.Scan.Stores.OwnerOffer (Tree)
open TopHash (Span)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

def twinWords : List (BitVec 32) :=
  [0x02880663,0x00083983,0x00d99e63,0x00883983,0x00f99a63,0x00100d13,0x01a82e23,
   0x01a42e23,0x00c0006f,0x02080813,0xfd9ff06f]

def twinAt (t : Tree) := TopSeek.loc (Site.owner t).seek 133
def twinEnd (t : Tree) := TopSeek.loc (Site.owner t).seek 144

theorem twin_code (t : Tree) : CodeAt image (twinAt t) twinWords := by
  cases t <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {t : Tree} {h : Hash} {s : MachineState}

private theorem twin_free (t : Tree) (k : Nat) (hk : k < 11) (u : MachineState)
    (pc : u.pc = twinAt t + BitVec.ofNat 64 (4*k)) : ¬ (Site.owner t).cut u := by
  rintro (e|e) <;> rw [e] at pc <;> cases t <;> interval_cases k <;> exact absurd pc (by decide)

private theorem pc_add (k j : Nat) (off : Word)
    (e : BitVec.ofNat 64 (4*k) + off = BitVec.ofNat 64 (4*j)) :
    twinAt t + BitVec.ofNat 64 (4*k) + off = twinAt t + BitVec.ofNat 64 (4*j) := by
  rw [BitVec.add_assoc, e]

private theorem pc0 {u : MachineState} (pc : u.pc = twinAt t) :
    u.pc = twinAt t + BitVec.ofNat 64 (4*0) := by
  rw [pc]; exact (BitVec.add_zero _).symm

/-- Offset 133 with x16 = x8: the scan is over. -/
theorem twin_done (pc : s.pc = twinAt t) (eq : s.getReg .x16 = s.getReg .x8) :
    Prefix image h (Site.owner t).cut s (s.setPC (twinEnd t)) 1 := by
  refine step (m := .branch .eq .x16 .x8 44) (twin_free t 0 (by decide) s (pc0 pc))
    (CodeAt.fetch_at (twin_code t) 0 _ rfl s (pc0 pc)) rfl ?_
  simp only [Micro.exec, CmpOp.eval, beq_iff_eq, if_pos eq, pc]
  cases t <;> rfl

/-- The state after a mismatching record, with x19 the last limb read. -/
def missNext (t : Tree) (s : MachineState) (y : Word) :=
  ((s.setReg .x19 y).setReg .x16 (s.getReg .x16 + 32)).setPC (twinAt t)

/-- The state after the first equal record. -/
def hitNext (t : Tree) (s : MachineState) :=
  let a := ((s.setReg .x19 (s.getMem (s.getReg .x16 + 8))).setReg .x26 (s.getReg .x0 + 1))
  ((a.setWord32 (s.getReg .x16 + 28) ((s.getReg .x0 + 1).truncate 32)).setWord32
    (s.getReg .x8 + 28) ((s.getReg .x0 + 1).truncate 32)).setPC (twinEnd t)

private theorem tail_steps (v : MachineState) (vpc : v.pc = twinAt t + BitVec.ofNat 64 (4*9)) :
    Prefix image h (Site.owner t).cut v
      ((v.setReg .x16 (v.getReg .x16 + 32)).setPC (twinAt t)) 2 := by
  let v1 := (v.setReg .x16 (v.getReg .x16 + 32)).setPC (twinAt t + BitVec.ofNat 64 (4*10))
  have b1 : Prefix image h (Site.owner t).cut v v1 1 := by
    refine step (m := .alu .x16 .add (.reg .x16) (.imm 32)) (twin_free t 9 (by decide) v vpc)
      (CodeAt.fetch_at (twin_code t) 9 _ rfl v vpc) rfl ?_
    simp only [Micro.exec, vpc]
    rw [pc_add 9 10 4 (by decide)]
    rfl
  have b2 : Prefix image h (Site.owner t).cut v1
      ((v.setReg .x16 (v.getReg .x16 + 32)).setPC (twinAt t)) 1 := by
    refine step (m := .jal .x0 (-40)) (twin_free t 10 (by decide) v1 rfl)
      (CodeAt.fetch_at (twin_code t) 10 _ rfl v1 rfl) rfl ?_
    simp only [Micro.exec]
    rw [show v1.pc + (-40) = twinAt t by
      change twinAt t + BitVec.ofNat 64 (4*10) + (-40) = twinAt t; bv_omega]
    rfl
  exact b1.trans b2

/-- A mismatching record: five or seven steps back to offset 133 at the next record. -/
theorem twin_miss (pc : s.pc = twinAt t) (ne : s.getReg .x16 ≠ s.getReg .x8)
    (span : Span (s.getReg .x16) 32)
    (miss : ¬ (s.getMem (s.getReg .x16) = s.getReg .x13 ∧
      s.getMem (s.getReg .x16 + 8) = s.getReg .x15)) :
    ∃ u k, Prefix image h (Site.owner t).cut s u k ∧ k ≤ 7 ∧ u.pc = twinAt t ∧
      u.mem = s.mem ∧ u.getReg .x16 = s.getReg .x16 + 32 ∧
      ∀ r, r ≠ .x16 → r ≠ .x19 → u.getReg r = s.getReg r := by
  let s1 := s.setPC (twinAt t + BitVec.ofNat 64 (4*1))
  have a1 : Prefix image h (Site.owner t).cut s s1 1 := by
    refine step (m := .branch .eq .x16 .x8 44) (twin_free t 0 (by decide) s (pc0 pc))
      (CodeAt.fetch_at (twin_code t) 0 _ rfl s (pc0 pc)) rfl ?_
    simp only [Micro.exec, CmpOp.eval, beq_iff_eq, if_neg ne, pc]
    rfl
  let s2 := (s1.setReg .x19 (s.getMem (s.getReg .x16))).setPC (twinAt t + BitVec.ofNat 64 (4*2))
  have a2 : Prefix image h (Site.owner t).cut s1 s2 1 := by
    refine step (m := .load .d .x19 .x16 0) (twin_free t 1 (by decide) s1 rfl)
      (CodeAt.fetch_at (twin_code t) 1 _ rfl s1 rfl) rfl ?_
    have v : accessValid (s1.getReg .x16 + 0) 8 = true :=
      span.valid 0 8 (by decide) (by decide) (.inr rfl)
    rw [Micro.exec, LoadKind.width, if_pos v]
    simp only [LoadKind.read, add_zero]
    rw [show s1.pc + 4 = twinAt t + BitVec.ofNat 64 (4*2) from pc_add 1 2 4 (by decide)]
    rfl
  by_cases first : s.getMem (s.getReg .x16) = s.getReg .x13
  · have second : s.getMem (s.getReg .x16 + 8) ≠ s.getReg .x15 := fun e => miss ⟨first,e⟩
    let s3 := s2.setPC (twinAt t + BitVec.ofNat 64 (4*3))
    have a3 : Prefix image h (Site.owner t).cut s2 s3 1 := by
      refine step (m := .branch .ne .x19 .x13 28) (twin_free t 2 (by decide) s2 rfl)
        (CodeAt.fetch_at (twin_code t) 2 _ rfl s2 rfl) rfl ?_
      have e : (s2.getReg .x19 != s2.getReg .x13) = false := by
        change (s.getMem (s.getReg .x16) != s.getReg .x13) = false
        rw [first]; exact bne_self_eq_false _
      simp only [Micro.exec, CmpOp.eval, e]
      rw [show s2.pc + 4 = twinAt t + BitVec.ofNat 64 (4*3) from pc_add 2 3 4 (by decide)]
      rfl
    let s4 := (s3.setReg .x19 (s.getMem (s.getReg .x16 + 8))).setPC (twinAt t + BitVec.ofNat 64 (4*4))
    have a4 : Prefix image h (Site.owner t).cut s3 s4 1 := by
      refine step (m := .load .d .x19 .x16 8) (twin_free t 3 (by decide) s3 rfl)
        (CodeAt.fetch_at (twin_code t) 3 _ rfl s3 rfl) rfl ?_
      have v : accessValid (s3.getReg .x16 + 8) 8 = true :=
        span.valid 8 8 (by decide) (by decide) (.inr rfl)
      rw [Micro.exec, LoadKind.width, if_pos v]
      simp only [LoadKind.read]
      rw [show s3.pc + 4 = twinAt t + BitVec.ofNat 64 (4*4) from pc_add 3 4 4 (by decide)]
      rfl
    let s5 := s4.setPC (twinAt t + BitVec.ofNat 64 (4*9))
    have a5 : Prefix image h (Site.owner t).cut s4 s5 1 := by
      refine step (m := .branch .ne .x19 .x15 20) (twin_free t 4 (by decide) s4 rfl)
        (CodeAt.fetch_at (twin_code t) 4 _ rfl s4 rfl) rfl ?_
      have e : (s4.getReg .x19 != s4.getReg .x15) = true := by
        change (s.getMem (s.getReg .x16 + 8) != s.getReg .x15) = true
        exact bne_iff_ne.mpr second
      simp only [Micro.exec, CmpOp.eval, e, if_true]
      rw [show s4.pc + 20 = twinAt t + BitVec.ofNat 64 (4*9) from pc_add 4 9 20 (by decide)]
    have a6 := tail_steps (h := h) s5 rfl
    refine ⟨_, 7, (((((a1.trans a2).trans a3).trans a4).trans a5).trans a6), le_rfl, rfl, rfl,
      ?_, fun r h16 h19 => ?_⟩
    · simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (show Reg.x16 ≠ .x0 by decide),
        s5, s4, s3, s2, s1, MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x19 ≠ .x16 by decide)]
    · simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h16.symm,
        s5, s4, s3, s2, s1, MachineState.getReg_setReg_ne _ _ _ _ h19.symm]
  · let s5 := s2.setPC (twinAt t + BitVec.ofNat 64 (4*9))
    have a3 : Prefix image h (Site.owner t).cut s2 s5 1 := by
      refine step (m := .branch .ne .x19 .x13 28) (twin_free t 2 (by decide) s2 rfl)
        (CodeAt.fetch_at (twin_code t) 2 _ rfl s2 rfl) rfl ?_
      have e : (s2.getReg .x19 != s2.getReg .x13) = true := by
        change (s.getMem (s.getReg .x16) != s.getReg .x13) = true
        exact bne_iff_ne.mpr first
      simp only [Micro.exec, CmpOp.eval, e, if_true]
      rw [show s2.pc + 28 = twinAt t + BitVec.ofNat 64 (4*9) from pc_add 2 9 28 (by decide)]
    have a6 := tail_steps (h := h) s5 rfl
    refine ⟨_, 5, (((a1.trans a2).trans a3).trans a6), by omega, rfl, rfl,
      ?_, fun r h16 h19 => ?_⟩
    · simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (show Reg.x16 ≠ .x0 by decide),
        s5, s2, s1, MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x19 ≠ .x16 by decide)]
    · simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h16.symm,
        s5, s2, s1, MachineState.getReg_setReg_ne _ _ _ _ h19.symm]

#print axioms twin_done
#print axioms twin_miss
/-- The first equal record: nine steps to offset 144, both twin flags set, x26 set. -/
theorem twin_hit (pc : s.pc = twinAt t) (ne : s.getReg .x16 ≠ s.getReg .x8)
    (span : Span (s.getReg .x16) 32) (dest : Span (s.getReg .x8) 32)
    (first : s.getMem (s.getReg .x16) = s.getReg .x13)
    (second : s.getMem (s.getReg .x16 + 8) = s.getReg .x15) :
    ∃ u, Prefix image h (Site.owner t).cut s u 9 ∧ u.pc = twinEnd t ∧
      u.mem = ((s.setWord32 (s.getReg .x16 + 28) ((s.getReg .x0 + 1).truncate 32)).setWord32
        (s.getReg .x8 + 28) ((s.getReg .x0 + 1).truncate 32)).mem ∧
      u.getReg .x26 = s.getReg .x0 + 1 ∧
      ∀ r, r ≠ .x19 → r ≠ .x26 → u.getReg r = s.getReg r := by
  let s1 := s.setPC (twinAt t + BitVec.ofNat 64 (4*1))
  have a1 : Prefix image h (Site.owner t).cut s s1 1 := by
    refine step (m := .branch .eq .x16 .x8 44) (twin_free t 0 (by decide) s (pc0 pc))
      (CodeAt.fetch_at (twin_code t) 0 _ rfl s (pc0 pc)) rfl ?_
    simp only [Micro.exec, CmpOp.eval, beq_iff_eq, if_neg ne, pc]
    rfl
  let s2 := (s1.setReg .x19 (s.getMem (s.getReg .x16))).setPC (twinAt t + BitVec.ofNat 64 (4*2))
  have a2 : Prefix image h (Site.owner t).cut s1 s2 1 := by
    refine step (m := .load .d .x19 .x16 0) (twin_free t 1 (by decide) s1 rfl)
      (CodeAt.fetch_at (twin_code t) 1 _ rfl s1 rfl) rfl ?_
    have v : accessValid (s1.getReg .x16 + 0) 8 = true :=
      span.valid 0 8 (by decide) (by decide) (.inr rfl)
    rw [Micro.exec, LoadKind.width, if_pos v]
    simp only [LoadKind.read, add_zero]
    rw [show s1.pc + 4 = twinAt t + BitVec.ofNat 64 (4*2) from pc_add 1 2 4 (by decide)]
    rfl
  let s3 := s2.setPC (twinAt t + BitVec.ofNat 64 (4*3))
  have a3 : Prefix image h (Site.owner t).cut s2 s3 1 := by
    refine step (m := .branch .ne .x19 .x13 28) (twin_free t 2 (by decide) s2 rfl)
      (CodeAt.fetch_at (twin_code t) 2 _ rfl s2 rfl) rfl ?_
    have e : (s2.getReg .x19 != s2.getReg .x13) = false := by
      change (s.getMem (s.getReg .x16) != s.getReg .x13) = false
      rw [first]; exact bne_self_eq_false _
    simp only [Micro.exec, CmpOp.eval, e]
    rw [show s2.pc + 4 = twinAt t + BitVec.ofNat 64 (4*3) from pc_add 2 3 4 (by decide)]
    rfl
  let s4 := (s3.setReg .x19 (s.getMem (s.getReg .x16 + 8))).setPC (twinAt t + BitVec.ofNat 64 (4*4))
  have a4 : Prefix image h (Site.owner t).cut s3 s4 1 := by
    refine step (m := .load .d .x19 .x16 8) (twin_free t 3 (by decide) s3 rfl)
      (CodeAt.fetch_at (twin_code t) 3 _ rfl s3 rfl) rfl ?_
    have v : accessValid (s3.getReg .x16 + 8) 8 = true :=
      span.valid 8 8 (by decide) (by decide) (.inr rfl)
    rw [Micro.exec, LoadKind.width, if_pos v]
    simp only [LoadKind.read]
    rw [show s3.pc + 4 = twinAt t + BitVec.ofNat 64 (4*4) from pc_add 3 4 4 (by decide)]
    rfl
  let s5 := s4.setPC (twinAt t + BitVec.ofNat 64 (4*5))
  have a5 : Prefix image h (Site.owner t).cut s4 s5 1 := by
    refine step (m := .branch .ne .x19 .x15 20) (twin_free t 4 (by decide) s4 rfl)
      (CodeAt.fetch_at (twin_code t) 4 _ rfl s4 rfl) rfl ?_
    have e : (s4.getReg .x19 != s4.getReg .x15) = false := by
      change (s.getMem (s.getReg .x16 + 8) != s.getReg .x15) = false
      rw [second]; exact bne_self_eq_false _
    simp only [Micro.exec, CmpOp.eval, e]
    rw [show s4.pc + 4 = twinAt t + BitVec.ofNat 64 (4*5) from pc_add 4 5 4 (by decide)]
    rfl
  let one := s.getReg .x0 + 1
  let s6 := (s5.setReg .x26 one).setPC (twinAt t + BitVec.ofNat 64 (4*6))
  have a6 : Prefix image h (Site.owner t).cut s5 s6 1 := by
    refine step (m := .alu .x26 .add (.reg .x0) (.imm 1)) (twin_free t 5 (by decide) s5 rfl)
      (CodeAt.fetch_at (twin_code t) 5 _ rfl s5 rfl) rfl ?_
    simp only [Micro.exec]
    rw [show s5.pc + 4 = twinAt t + BitVec.ofNat 64 (4*6) from pc_add 5 6 4 (by decide)]
    rfl
  let s7 := (s6.setWord32 (s.getReg .x16 + 28) (one.truncate 32)).setPC
    (twinAt t + BitVec.ofNat 64 (4*7))
  have a7 : Prefix image h (Site.owner t).cut s6 s7 1 := by
    refine step (m := .store .w .x16 .x26 28) (twin_free t 6 (by decide) s6 rfl)
      (CodeAt.fetch_at (twin_code t) 6 _ rfl s6 rfl) rfl ?_
    have v : accessValid (s6.getReg .x16 + 28) 4 = true :=
      span.valid 28 4 (by decide) (by decide) (.inl rfl)
    rw [Micro.exec, StoreKind.width, if_pos v]
    rw [show s6.pc + 4 = twinAt t + BitVec.ofNat 64 (4*7) from pc_add 6 7 4 (by decide)]
    rfl
  let s8 := (s7.setWord32 (s.getReg .x8 + 28) (one.truncate 32)).setPC
    (twinAt t + BitVec.ofNat 64 (4*8))
  have a8 : Prefix image h (Site.owner t).cut s7 s8 1 := by
    refine step (m := .store .w .x8 .x26 28) (twin_free t 7 (by decide) s7 rfl)
      (CodeAt.fetch_at (twin_code t) 7 _ rfl s7 rfl) rfl ?_
    have v : accessValid (s7.getReg .x8 + 28) 4 = true :=
      dest.valid 28 4 (by decide) (by decide) (.inl rfl)
    rw [Micro.exec, StoreKind.width, if_pos v]
    rw [show s7.pc + 4 = twinAt t + BitVec.ofNat 64 (4*8) from pc_add 7 8 4 (by decide)]
    rfl
  have a9 : Prefix image h (Site.owner t).cut s8 (s8.setPC (twinEnd t)) 1 := by
    refine step (m := .jal .x0 12) (twin_free t 8 (by decide) s8 rfl)
      (CodeAt.fetch_at (twin_code t) 8 _ rfl s8 rfl) rfl ?_
    simp only [Micro.exec]
    rw [show s8.pc + 12 = twinEnd t by
      change twinAt t + BitVec.ofNat 64 (4*8) + 12 = twinEnd t
      unfold twinAt twinEnd TopSeek.loc; bv_omega]
    rfl
  have gw : ∀ (u : MachineState) (q : Word) (v : BitVec 32) (r : Reg),
      (u.setWord32 q v).getReg r = u.getReg r := fun _ _ _ _ => rfl
  refine ⟨_, ((((((((a1.trans a2).trans a3).trans a4).trans a5).trans a6).trans a7).trans a8).trans a9),
    rfl, rfl, ?_, fun r h19 h26 => ?_⟩
  · simp only [s8, s7, s6, MachineState.getReg_setPC, gw,
      MachineState.getReg_setReg_eq (show Reg.x26 ≠ .x0 by decide)]
    rfl
  · simp only [s8, s7, s6, s5, s4, s3, s2, s1, MachineState.getReg_setPC, gw,
      MachineState.getReg_setReg_ne _ _ _ _ h26.symm, MachineState.getReg_setReg_ne _ _ _ _ h19.symm]

#print axioms twin_hit
/-- Record x holds the new digest (x13, x15). -/
def Eqd (s : MachineState) (x : Word) :=
  s.getMem x = s.getReg .x13 ∧ s.getMem (x+8) = s.getReg .x15

theorem sw_congr {u v : MachineState} (e : u.mem = v.mem) (a : Word) (x : BitVec 32) :
    (u.setWord32 a x).mem = (v.setWord32 a x).mem := by
  unfold MachineState.setWord32 MachineState.setMem MachineState.getMem
  simp only [e]

private theorem rec_ne {q : Word} {a n : Nat} (fit : q.toNat + 32*n < 2^64) (lt : a < n) :
    q + BitVec.ofNat 64 (32*a) ≠ q + BitVec.ofNat 64 (32*n) := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 32*a < 2^64), Nat.mod_eq_of_lt (by omega : 32*n < 2^64),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

private theorem miss_run (pc : s.pc = twinAt t) (n : Nat) {q : Word}
    (start : s.getReg .x16 = q) (last : s.getReg .x8 = q + BitVec.ofNat 64 (32*n))
    (fit : q.toNat + 32*n < 2^64)
    (spans : ∀ a < n, Span (q + BitVec.ofNat 64 (32*a)) 32) :
    ∀ a ≤ n, (∀ b < a, ¬ Eqd s (q + BitVec.ofNat 64 (32*b))) →
      ∃ v k, Prefix image h (Site.owner t).cut s v k ∧ k ≤ 7*a ∧ v.pc = twinAt t ∧
        v.mem = s.mem ∧ v.getReg .x16 = q + BitVec.ofNat 64 (32*a) ∧
        ∀ r, r ≠ .x16 → r ≠ .x19 → v.getReg r = s.getReg r := by
  intro a
  induction a with
  | zero =>
    intro _ _
    exact ⟨s, 0, .refl, le_rfl, pc, rfl, by rw [start]; exact (BitVec.add_zero _).symm,
      fun _ _ _ => rfl⟩
  | succ a ih =>
    intro le no
    obtain ⟨v, k, run, bound, vpc, vmem, v16, vr⟩ := ih (by omega) (fun b hb => no b (by omega))
    have gm : ∀ x, v.getMem x = s.getMem x := fun x => by
      unfold MachineState.getMem; rw [vmem]
    have ne : v.getReg .x16 ≠ v.getReg .x8 := by
      rw [v16, vr _ (by decide) (by decide), last]
      exact rec_ne fit (by omega)
    have miss : ¬ (v.getMem (v.getReg .x16) = v.getReg .x13 ∧
        v.getMem (v.getReg .x16 + 8) = v.getReg .x15) := by
      rw [gm, gm, vr .x13 (by decide) (by decide), vr .x15 (by decide) (by decide), v16]
      exact no a (by omega)
    obtain ⟨u, k', step', bound', upc, umem, u16, ur⟩ :=
      twin_miss (h := h) vpc ne (by rw [v16]; exact spans a (by omega)) miss
    refine ⟨u, k+k', run.trans step', by omega, upc, umem.trans vmem, ?_,
      fun r h16 h19 => (ur r h16 h19).trans (vr r h16 h19)⟩
    rw [u16, v16, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    rfl

/-- The whole twin scan over the n old records q, q+32, ... before the new record at x8. -/
theorem twin_scan (pc : s.pc = twinAt t) (n : Nat) {q : Word}
    (start : s.getReg .x16 = q) (last : s.getReg .x8 = q + BitVec.ofNat 64 (32*n))
    (fit : q.toNat + 32*n < 2^64)
    (spans : ∀ a < n, Span (q + BitVec.ofNat 64 (32*a)) 32) (dest : Span (s.getReg .x8) 32) :
    ∃ u k, Prefix image h (Site.owner t).cut s u k ∧ k ≤ 7*n+9 ∧ u.pc = twinEnd t ∧
      (∀ r, r ≠ .x16 → r ≠ .x19 → r ≠ .x26 → u.getReg r = s.getReg r) ∧
      (((∀ a < n, ¬ Eqd s (q + BitVec.ofNat 64 (32*a))) ∧ u.mem = s.mem ∧
          u.getReg .x26 = s.getReg .x26) ∨
       ∃ a < n, (∀ b < a, ¬ Eqd s (q + BitVec.ofNat 64 (32*b))) ∧
         Eqd s (q + BitVec.ofNat 64 (32*a)) ∧
         u.mem = ((s.setWord32 (q + BitVec.ofNat 64 (32*a) + 28)
           ((s.getReg .x0 + 1).truncate 32)).setWord32 (s.getReg .x8 + 28)
           ((s.getReg .x0 + 1).truncate 32)).mem ∧
         u.getReg .x26 = s.getReg .x0 + 1) := by
  classical
  by_cases any : ∃ a < n, Eqd s (q + BitVec.ofNat 64 (32*a))
  · let a := Nat.find any
    obtain ⟨lt, hit⟩ := Nat.find_spec any
    have prior : ∀ b < a, ¬ Eqd s (q + BitVec.ofNat 64 (32*b)) :=
      fun b hb e => Nat.find_min any hb ⟨by omega, e⟩
    obtain ⟨v, k, run, bound, vpc, vmem, v16, vr⟩ :=
      miss_run (h := h) pc n start last fit spans a lt.le prior
    have gm : ∀ x, v.getMem x = s.getMem x := fun x => by
      unfold MachineState.getMem; rw [vmem]
    have v8 : v.getReg .x8 = s.getReg .x8 := vr _ (by decide) (by decide)
    have ne : v.getReg .x16 ≠ v.getReg .x8 := by
      rw [v16, v8, last]; exact rec_ne fit lt
    obtain ⟨u, run', upc, umem, u26, ur⟩ := twin_hit (h := h) vpc ne
      (by rw [v16]; exact spans a lt) (by rw [v8]; exact dest)
      (by rw [gm, v16, vr .x13 (by decide) (by decide)]; exact hit.1)
      (by rw [gm, v16, vr .x15 (by decide) (by decide)]; exact hit.2)
    have v0 : v.getReg .x0 = s.getReg .x0 := vr _ (by decide) (by decide)
    refine ⟨u, k+9, run.trans run', by omega, upc,
      fun r h16 h19 h26 => (ur r h19 h26).trans (vr r h16 h19), .inr ⟨a, lt, prior, hit, ?_, ?_⟩⟩
    · rw [umem, v16, v8, v0]
      exact sw_congr (sw_congr vmem _ _) _ _
    · rw [u26, v0]
  · have none : ∀ a < n, ¬ Eqd s (q + BitVec.ofNat 64 (32*a)) := fun a ha e => any ⟨a, ha, e⟩
    obtain ⟨v, k, run, bound, vpc, vmem, v16, vr⟩ :=
      miss_run (h := h) pc n start last fit spans n le_rfl none
    have eq : v.getReg .x16 = v.getReg .x8 := by
      rw [v16, vr _ (by decide) (by decide), last]
    refine ⟨_, k+1, run.trans (twin_done vpc eq), by omega, rfl,
      fun r h16 h19 _ => vr r h16 h19, .inl ⟨none, vmem, vr .x26 (by decide) (by decide)⟩⟩

#print axioms twin_scan
end Alias29.U2752.LogHeads.Bucket.Site.S11
