import LeafPolyCall2752

/-! Each coefficient pass reads the PRF answers from high to low in
four-byte limbs, writing back one quotient word with SW per limb. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def limb (i : Nat) : Word := BitVec.ofNat 64 (0x4000 + 4*i)
def limbRegs : List Reg := [.x16,.x28] ++ callRegs
def limbPC (sign : Bool) (i : Nat) := if i = 0 then coefficient sign + 36 else coefficient sign + 16
def OutsideAnswers (a : Word) := a.toNat < 0x4000 ∨ 0x41a0 ≤ a.toNat

variable {sign : Bool} {site : Site} {s : MachineState} {i : Nat}

theorem limb_nat (hi : i ≤ 104) : (limb i).toNat = 0x4000 + 4*i := by
  rw [limb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem valid (hi : i < 104) : accessValid (limb i) 4 = true := by
  apply accessValid_of_nat <;> rw [limb_nat (by omega)]
  · unfold MEMORY_BYTES
    omega
  · omega

namespace Site

def limbPC (site : Site) (i : Nat) := if i = 0 then coefficient site + 36 else coefficient site + 16

private theorem advance (hi : i < 104)
    (pc : s.pc = coefficient site + 16) (ptr : s.getReg .x28 = limb (i+1)) :
    ∃ t, Steps (image site) s 2 2 t ∧ t.pc = callPC site false ∧
      t.getReg .x28 = limb i ∧ t.getReg .x16 = (s.getWord32 (limb i)).zeroExtend 64 ∧
      RegsPreserved [.x16,.x28] s t ∧ t.mem = s.mem := by
  let u := (s.setReg .x28 (limb i)).setPC (coefficient site + 20)
  have f : fetch (image site) s = some (.base (.ADDI .x28 .x28 (-4))) :=
    (CodeAt.fetch_at (coef_at site) 4 0xffce0e13 rfl s pc).trans rfl
  have step : Steps (image site) s 1 1 u := by
    refine .step f ?_ (.refl _)
    rw [classify_sound (m := .alu .x28 .add (.reg .x28) (.imm (-4))) rfl, Micro.exec,
      BinOp.eval, Src.eval, Src.eval, pc, ptr, BitVec.add_assoc (coefficient site)]
    have sub : limb (i+1) + (-4) = limb i := by
      rw [limb, Nat.mul_add, ← Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]
      exact BitVec.add_zero _
    rw [sub]
    rfl
  have g : fetch (image site) u = some (.base (.LWU .x16 .x28 0)) :=
    (CodeAt.fetch_at (coef_at site) 5 0x000e6803 rfl u rfl).trans rfl
  let t := (u.setReg .x16 ((s.getWord32 (limb i)).zeroExtend 64)).setPC (callPC site false)
  have load : Steps (image site) u 1 1 t := by
    refine .step g ?_ (.refl _)
    rw [classify_sound (m := .load .wu .x16 .x28 0) rfl, Micro.exec, add_zero,
      show u.getReg .x28 = limb i by rfl, LoadKind.width, if_pos (valid hi),
      show u.pc = coefficient site + 20 by rfl, BitVec.add_assoc]
    rfl
  refine ⟨t, step.trans load, rfl, rfl, rfl, ?_, rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem write (hi : i < 104) (pc : s.pc = callPC site false + 4)
    (ptr : s.getReg .x28 = limb i) (beg : s.getReg .x29 = 0x4000) :
    ∃ t, Steps (image site) s 2 2 t ∧ t.pc = limbPC site i ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      t.mem = (s.setWord32 (limb i) ((s.getReg .x25).truncate 32)).mem ∧
      ∀ a, OutsideAnswers a → t.getMem a = s.getMem a := by
  let u := (s.setWord32 (limb i) ((s.getReg .x25).truncate 32)).setPC (coefficient site + 32)
  have p : s.pc = coefficient site + 28 := pc.trans (by rw [callPC, if_neg (by decide), BitVec.add_assoc]; rfl)
  have f : fetch (image site) s = some (.base (.SW .x28 .x25 0)) :=
    (CodeAt.fetch_at (coef_at site) 7 0x019e2023 rfl s p).trans rfl
  have step : Steps (image site) s 1 1 u := by
    refine .step f ?_ (.refl _)
    rw [classify_sound (m := .store .w .x28 .x25 0) rfl, Micro.exec, add_zero, ptr,
      StoreKind.width, if_pos (valid hi), p, BitVec.add_assoc]
    rfl
  have g : fetch (image site) u = some (.base (.BNE .x28 .x29 (-16))) :=
    (CodeAt.fetch_at (coef_at site) 8 0xffde18e3 rfl u rfl).trans rfl
  have jump : Steps (image site) u 1 1 (u.setPC (limbPC site i)) := by
    refine .step g ?_ (.refl _)
    rw [classify_sound (m := .branch .ne .x28 .x29 (-16)) rfl, Micro.exec,
      show u.getReg .x28 = limb i from ptr, show u.getReg .x29 = 0x4000 from beg,
      show u.pc = coefficient site + 32 from rfl, CmpOp.eval, limbPC]
    by_cases h : i = 0
    · subst i
      rw [if_neg (by decide), if_pos rfl, BitVec.add_assoc]
      rfl
    · have ne : limb i ≠ 0x4000 := by
        intro same
        have e := congrArg BitVec.toNat same
        rw [limb_nat (by omega)] at e
        change 0x4000 + 4*i = 0x4000 at e
        omega
      rw [if_pos (bne_iff_ne.mpr ne), if_neg h, BitVec.add_assoc]
      rfl
  refine ⟨_, step.trans jump, rfl, fun r => rfl, rfl, ?_⟩
  intro a ha
  have ne : a ≠ alignToDword (limb i) := by
    rintro rfl
    unfold OutsideAnswers at ha
    rw [alignToDword_toNat, limb_nat (by omega)] at ha
    omega
  exact MachineState.getMem_setMem_ne ne

end Site

abbrev Mem := Word → Word
def getLimb (m : Mem) (i : Nat) :=
  LoadKind.wu.fromWord (m (alignToDword (limb i))) (byteOffset (limb i))
def putLimb (m : Mem) (i : Nat) (q : Word) : Mem := fun a =>
  if a = alignToDword (limb i) then
    StoreKind.w.merge (m (alignToDword (limb i))) (byteOffset (limb i)) q
  else m a

private def descend (f : Mem → Nat → Triple → Word × Triple) : Nat → Mem → Triple → Mem × Triple
  | 0,m,a => (m,a)
  | i+1,m,a => descend f i (putLimb m i (f m i a).1) (f m i a).2

private theorem descend_step {f : Mem → Nat → Triple → Word × Triple} {m : Mem}
    {a : Triple} {i : Nat} {q : Word} {r : Triple} (h : (q,r) = f m i a) :
    descend f i (putLimb m i q) r = descend f (i+1) m a := by
  conv_rhs => rw [descend, ← h]

def digit (m : Mem) (i : Nat) (a : Triple) : Word × Triple :=
  madd a 0x100000000 (getLimb m i,0,0) 131

/-- One full pass of long division. The first output is the updated
answer memory and the second is the coefficient in x13 through x15. -/
def pass := descend digit

theorem pass_zero (m : Mem) (a : Triple) : pass 0 m a = (m,a) := rfl

theorem pass_step {n : Nat} {m : Mem} {a : Triple} {q : Word} {r : Triple}
    (h : digit m n a = (q,r)) :
    pass (n+1) m a = pass n (putLimb m n q) r :=
  (descend_step h.symm).symm

structure Constants (s : MachineState) : Prop where
  first : s.getReg .x29 = 0x4000
  mul : s.getReg .x19 = 0x100000000
  mid : s.getReg .x17 = 0
  hi : s.getReg .x18 = 0
  radix : s.getReg .x26 = 131

theorem Constants.keep {t : MachineState} {clob : List Reg} (h : Constants s)
    (r : RegsPreserved clob s t)
    (kept : ∀ x ∈ [.x29,.x19,.x17,.x18,.x26], x ∉ clob) : Constants t :=
  ⟨(r _ (kept _ (by decide))).trans h.first, (r _ (kept _ (by decide))).trans h.mul,
    (r _ (kept _ (by decide))).trans h.mid, (r _ (kept _ (by decide))).trans h.hi,
    (r _ (kept _ (by decide))).trans h.radix⟩

namespace Site

theorem limbs_run (n : Nat) (bound : n ≤ 104) (pc : s.pc = limbPC site n)
    (ptr : s.getReg .x28 = limb n) (h : Constants s) :
    ∃ t, Steps (image site) s (45*n) (66*n) t ∧ t.pc = coefficient site + 36 ∧
      RegsPreserved limbRegs s t ∧ (∀ a, OutsideAnswers a → t.getMem a = s.getMem a) ∧
      (t.mem, acc t) = pass n s.mem (acc s) := by
  induction n generalizing s with
  | zero => exact ⟨s, .refl _, pc, .refl _ _, fun _ _ => rfl, rfl⟩
  | succ i ih =>
    obtain ⟨u, ru, upc, ui, val, ur, um⟩ := advance bound pc ptr
    obtain ⟨v, rv, vpc, vr, vm, out⟩ := call_run upc
    have uv : RegsPreserved limbRegs s v := ur.trans vr (by decide) (by decide)
    have vi := (vr .x28 (by decide)).trans ui
    have vb := (uv .x29 (by decide)).trans h.first
    obtain ⟨w, rw', wpc, wr, wm, frame⟩ := write bound vpc vi vb
    have keeps : RegsPreserved limbRegs s w := fun r hr => (wr r).trans (uv r hr)
    obtain ⟨t, rt, tpc, tr, tm, data⟩ := ih (s := w) (Nat.le_of_succ_le bound) wpc
      ((wr _).trans vi) (h.keep keeps (by decide))
    refine ⟨t, (((ru.trans rv).trans rw').trans rt).of_eq (by clear * - i; omega) (by clear * - i; omega), tpc,
      fun x hx => (tr x hx).trans (keeps x hx), ?_, ?_⟩
    · intro a ha
      exact (tm a ha).trans ((frame _ ha).trans (congrFun (vm.trans um) a))
    · have input : addend u = (getLimb s.mem i,0,0) := by
        unfold addend
        rw [val, ur .x17 (by decide), ur .x18 (by decide), h.mid, h.hi]
        rfl
      have same : acc u = acc s := by
        unfold acc
        rw [ur .x13 (by decide), ur .x14 (by decide), ur .x15 (by decide)]
      rw [same, input, (ur _ (by decide : Reg.x19 ∉ [.x16,.x28])).trans h.mul,
        (ur _ (by decide : Reg.x26 ∉ [.x16,.x28])).trans h.radix] at out
      have written : w.mem = putLimb v.mem i (v.getReg .x25) := by
        rw [wm]
        change (StoreKind.w.write v (limb i) (v.getReg .x25)).mem = _
        rw [StoreKind.write_sub _ _ _ _ (by decide)]
        funext a
        simp [MachineState.setMem, putLimb, MachineState.getMem]
      have result : acc w = acc v := by unfold acc; rw [wr, wr, wr]
      rw [data, written, vm, um, result]
      exact descend_step (f := digit) (i := i) (m := s.mem) (a := acc s) out

end Site

theorem limbs_run (n : Nat) (bound : n ≤ 104) (pc : s.pc = limbPC sign n)
    (ptr : s.getReg .x28 = limb n) (h : Constants s) :
    ∃ t, Steps (image sign) s (45*n) (66*n) t ∧ t.pc = coefficient sign + 36 ∧
      RegsPreserved limbRegs s t ∧ (∀ a, OutsideAnswers a → t.getMem a = s.getMem a) ∧
      (t.mem, acc t) = pass n s.mem (acc s) :=
  Site.limbs_run (site := .top sign) n bound pc ptr h

#print axioms limbs_run
end Alias29.U2752.LeafPoly

-- rss41002
