import LeafLimb2752

/-! Convert the HT3 group answer buffer to coefficient triples. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def coefRegs : List Reg := [.x8,.x30] ++ limbRegs
def coefPC (sign : Bool) (left : Nat) :=
  if left = 0 then coefficient sign + 60 else coefficient sign

def putCoeff (m : Mem) (i : Nat) (v : Triple) : Mem := fun a =>
  if a = coeff i + 16 then v.2.2 else if a = coeff i + 8 then v.2.1 else
  if a = coeff i then v.1 else m a

/-- Each pass starts with an empty accumulator but reads the quotient
limbs left by the preceding pass. -/
def convert (n : Nat) : Nat → Nat → Mem → Mem
  | 0, _, m => m
  | left+1, i, m =>
    let result := pass n m (0,0,0)
    convert n left (i+1) (putCoeff result.1 i result.2)

attribute [local irreducible] pass

def OutsideCoeffs (a : Word) := OutsideAnswers a ∧ (a.toNat < 0x5000 ∨ 0x5258 ≤ a.toNat)

private def clearCode := (coefCode false).take 4
private def storeCode := ((coefCode false).drop 9).take 6
abbrev clearPart.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.c 0#64), r14 := (.c 0#64), r15 := (.c 0#64), r28 := (.reg .x12) }, [], []⟩, (.c 0x1010#64), .fuel, 4, 4⟩
theorem clearPart : (symRun {} clearCode 0x1000 4) = some clearPart.res := by rfl
abbrev storePart.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x30) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r8 := (.bin .add (.reg .x8) (.c 24#64)), r30 := e0 }, [(⟨(some (.reg .x8)), 16#64⟩, (.reg .x15)), (⟨(some (.reg .x8)), 8#64⟩, (.reg .x14)), (⟨(some (.reg .x8)), 0#64⟩, (.reg .x13))], [.valid ⟨(some (.reg .x8)), 16#64⟩ 8, .valid ⟨(some (.reg .x8)), 8#64⟩ 8, .valid ⟨(some (.reg .x8)), 0#64⟩ 8]⟩, (.ite .ne e0 (.c 0#64) (.c 0xfdc#64) (.c 0x1018#64)), .branch, 6, 6⟩
theorem storePart : (symRun {} storeCode 0x1000 6) = some storePart.res := by rfl

variable {sign : Bool} {site : Site} {s : MachineState} {i n k : Nat}

namespace Site

def coefPC (site : Site) (left : Nat) :=
  if left = 0 then coefficient site + 60 else coefficient site

private theorem clear (pc : s.pc = coefficient site) (pos : 0 < n)
    (endptr : s.getReg .x12 = limb n) :
    ∃ t, Steps (image site) s 4 4 t ∧ t.pc = limbPC site n ∧
      RegsPreserved coefRegs s t ∧ t.mem = s.mem ∧ t.getReg .x28 = limb n ∧
      t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x30 = s.getReg .x30 ∧ acc t = (0,0,0) := by
  have code : CodeAt (image site) (coefficient site + 0) clearCode :=
    CodeAt.sub (coef_at site) 0 4 (by simp [coef,coefCode])
  have r := symRun_reloc clearPart rfl code s (by rw [pc, add_zero]) True.intro
  rw [limbPC, if_neg (by omega : n ≠ 0)]
  exact ⟨_,r,bv_reloc_off _ 0 0x1010 16 (by decide),SymState.regsPreserved rfl _ _,
    rfl,endptr,rfl,rfl,rfl⟩

private theorem store (pc : s.pc = coefficient site + 36) (bound : i < 25)
    (size : k < 25) (ptr : s.getReg .x8 = coeff i)
    (left : s.getReg .x30 = BitVec.ofNat 64 (k+1)) :
    ∃ t, Steps (image site) s 6 6 t ∧ t.pc = coefPC site k ∧
      RegsPreserved coefRegs s t ∧ t.getReg .x8 = coeff (i+1) ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧ t.mem = putCoeff s.mem i (acc s) := by
  have code : CodeAt (image site) (coefficient site + 36) storeCode :=
    CodeAt.sub (coef_at site) 9 6 (by simp [coef,coefCode])
  have zero : accessValid (coeff i) 8 = true := by
    simpa using valid_coeff bound (d := 0) (by decide)
  have r := symRun_reloc storePart rfl code s pc (by
    simp only [Result.obligs,storePart.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,BitVec.add_zero]
    exact ⟨valid_coeff bound (by decide),valid_coeff bound (by decide),zero⟩)
  have dec : s.getReg .x30 + (-1#64) = BitVec.ofNat 64 k := by
    rw [left, BitVec.ofNat_add]
    exact add_neg_cancel_right _ _
  refine ⟨_,r,?_,SymState.regsPreserved rfl _ _,?_,dec,?_⟩
  · change (if s.getReg .x30 + (-1#64) != 0#64 then 0xfdc#64 else 0x1018#64) +
      (coefficient site + 36 - 0x1000#64) = _
    rw [dec, coefPC]
    by_cases h : k = 0
    · subst k
      rw [if_neg (by decide), if_pos rfl]
      exact bv_reloc_off _ 36 0x1018 60 (by decide)
    · have ne : BitVec.ofNat 64 k ≠ 0#64 := by
        intro eq
        have e := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
        exact h e
      rw [if_pos (bne_iff_ne.mpr ne), if_neg h]
      simpa using bv_reloc_off (coefficient site) 36 0xfdc 0 (by decide)
  · change s.getReg .x8 + 24 = _
    rw [ptr, coeff_succ]
  · unfold putCoeff
    rw [← ptr]
    funext a
    change (if a = s.getReg .x8 + 16 then s.getReg .x15 else
      if a = s.getReg .x8 + 8 then s.getReg .x14 else
      if a = s.getReg .x8 + 0 then s.getReg .x13 else s.getMem a) = _
    rw [add_zero]
    rfl

private theorem put_outside (hi : i < 25) (m : Mem) (v : Triple) (a : Word)
    (ha : OutsideCoeffs a) : putCoeff m i v a = m a := by
  have away := ha.2
  have ne (d : Word) (hd : d.toNat ≤ 16) : a ≠ coeff i + d := by
    rintro rfl
    rw [BitVec.toNat_add, coeff_nat (by omega), Nat.mod_eq_of_lt (by omega)] at away
    omega
  have zero := ne 0 (by decide)
  rw [add_zero] at zero
  rw [putCoeff, if_neg (ne _ (by decide)), if_neg (ne _ (by decide)), if_neg zero]

theorem convert_run (k : Nat) (size : i+k ≤ 25) (pos : 0 < n) (bound : n ≤ 104)
    (pc : s.pc = coefPC site k) (ptr : s.getReg .x8 = coeff i)
    (left : s.getReg .x30 = BitVec.ofNat 64 k)
    (endptr : s.getReg .x12 = limb n) (h : Constants s) :
    ∃ t, Steps (image site) s ((10+45*n)*k) ((10+66*n)*k) t ∧
      t.pc = coefficient site + 60 ∧ RegsPreserved coefRegs s t ∧ t.getReg .x8 = coeff (i+k) ∧
      (∀ a, OutsideCoeffs a → t.getMem a = s.getMem a) ∧ t.mem = convert n k i s.mem := by
  induction k generalizing s i with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero]
    exact ⟨s,.refl _,pc,.refl _ _,ptr,fun _ _ => rfl,rfl⟩
  | succ k ih =>
    obtain ⟨u,r,upc,ur,um,ui,u8,u30,ua⟩ := clear (site := site) pc pos endptr
    obtain ⟨v,q,vpc,vr,vm,data⟩ := limbs_run n bound upc ui (h.keep ur (by decide))
    obtain ⟨w,y,wpc,wr,w8,w30,wm⟩ := store vpc (by omega : i < 25) (by omega : k < 25)
      ((vr _ (by decide)).trans (u8.trans ptr)) ((vr _ (by decide)).trans (u30.trans left))
    have keeps : RegsPreserved coefRegs s w := fun x hx =>
      (wr x hx).trans ((vr x (by
        intro mem
        exact hx ((show ∀ x ∈ limbRegs, x ∈ coefRegs by decide) _ mem))).trans (ur x hx))
    obtain ⟨t,z,tpc,tr,t8,tm,out⟩ := ih (i := i+1) (by omega) wpc w8 w30
      ((keeps _ (by decide)).trans endptr) (h.keep keeps (by decide))
    refine ⟨t, (((r.trans q).trans y).trans z).of_eq ?_ ?_, tpc,
      fun x hx => (tr x hx).trans (keeps x hx), ?_, ?_, ?_⟩
    · rw [Nat.mul_succ]; omega
    · rw [Nat.mul_succ]; omega
    · rw [t8, show i+1+k = i+(k+1) by omega]
    · intro a ha
      rw [tm a ha]
      change w.mem a = _
      rw [wm, put_outside (by omega) _ _ a ha]
      exact (vm a ha.1).trans (congrFun um a)
    · rw [ua, um] at data
      rw [out, wm, convert, ← data]

end Site

theorem convert_run (k : Nat) (size : i+k ≤ 25) (pos : 0 < n) (bound : n ≤ 104)
    (pc : s.pc = coefPC sign k) (ptr : s.getReg .x8 = coeff i)
    (left : s.getReg .x30 = BitVec.ofNat 64 k)
    (endptr : s.getReg .x12 = limb n) (h : Constants s) :
    ∃ t, Steps (image sign) s ((10+45*n)*k) ((10+66*n)*k) t ∧
      t.pc = coefficient sign + 60 ∧ RegsPreserved coefRegs s t ∧ t.getReg .x8 = coeff (i+k) ∧
      (∀ a, OutsideCoeffs a → t.getMem a = s.getMem a) ∧ t.mem = convert n k i s.mem :=
  Site.convert_run (site := .top sign) k size pos bound pc ptr left endptr h

#print axioms convert_run
end Alias29.U2752.LeafPoly
