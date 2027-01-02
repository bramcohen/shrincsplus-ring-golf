import SignOfferZeroCalls

/-! Decode the cutoff and carry branches. A miss returns zero to the caller,
a hit falls through with both limbs of the exact unrank index. -/
namespace Alias29.U2752.Signer.OfferZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open Uniform2752.CountScreen
open Uniform2753.CountScreen.Rates (hits)
variable {s t u : MachineState} {pc : Word} {n : Nat}

def Match (s : MachineState) : Prop :=
  (input s).toNat < Draw.cutoff 0 ∧
    quotient s % newCT 0 = (s.getMem 0x18f0).toNat

private theorem threshold (p : s.pc = 0x21ec) :
    ∃ t, Steps program s 5 5 t ∧ (t.pc =
      if (s.getReg .x6).toNat < hits * newCT 0 then 0x2200 else 0x2214) ∧
      Saved s t ∧ pair t = pair s ∧ t.getReg .x6 = s.getReg .x6 := by
  have h := symRun_reloc cutoff rfl (at_region 0x21ec 5 (by decide)
    (by decide) (by decide)) s p True.intro
  refine ⟨_,h,?_,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl⟩
  change (if !(s.getReg .x6).ult (BitVec.ofNat 64 (hits * newCT 0)) then (4136:Word)
    else 4116) + (0x21ec-0x1000) = _
  have e : (BitVec.ofNat 64 (hits * newCT 0)).toNat = hits * newCT 0 := by decide
  by_cases lt : (s.getReg .x6).toNat < hits * newCT 0 <;>
    simp only [BitVec.ult,e,lt,decide_true,decide_false,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false] <;> rfl

private theorem target (p : s.pc = 0x2200) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps program s 5 8 t ∧ (t.pc =
      if (s.getReg .x6).toNat % newCT 0 = (s.getMem 0x18f0).toNat
      then 0x221c else 0x2214) ∧ Saved s t ∧ pair t = pair s := by
  have h := symRun_reloc carry rfl (at_region 0x2200 5 (by decide)
    (by decide) (by decide)) s p (by
      simp only [Result.obligs, carry.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
      decide)
  refine ⟨_,h,?_,⟨rfl,rfl,fun _ => rfl⟩,rfl⟩
  change (if rv64_remu (s.getReg .x6) 54398 == s.getMem (s.getReg .x2 + 32)
    then (4124:Word) else 4116) + (0x2200-0x1000) = _
  have e : (rv64_remu (s.getReg .x6) 54398).toNat =
      (s.getReg .x6).toNat % newCT 0 := BitVec.toNat_umod
  simp only [base,show (0x18d0:Word)+32 = 0x18f0 from rfl,beq_iff_eq,
    ← BitVec.toNat_inj,e]
  split <;> rfl

private theorem miss (p : s.pc = 0x2214) :
    ∃ t, Steps program s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Saved s t ∧ t.getReg .x10 = 0 := by
  have h := at_region 0x2214 2 (by decide) (by decide) (by decide)
  have f : fetch program s = some (.base (.ADDI .x10 .x0 0)) := (h.fetch s p).trans rfl
  have a : Steps program s 1 1 ((s.setReg .x10 0).setPC (s.pc + 4)) :=
    .step f rfl (.refl _)
  have b := Steps.of_ret h 1 rfl ((s.setReg .x10 0).setPC (s.pc + 4)) (by
    change s.pc + 4 = _; rw [p]; rfl)
  exact ⟨_,a.trans b,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl⟩

theorem gate (p : s.pc = 0x2134) (src : s.getReg .x12 = 0x4040)
    (base : s.getReg .x2 = 0x18d0) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 73 ∧ Saved s t ∧
      ((¬Match s ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0) ∨
       (Match s ∧ t.pc = 0x221c ∧ pair t = rank s)) := by
  obtain ⟨t,d,c,e,le,pc,a,q,r⟩ := divide p src
  obtain ⟨u,f,p',b,r',q'⟩ := threshold pc
  have cond : quotient s < hits * newCT 0 ↔ (input s).toNat < Draw.cutoff 0 :=
    Nat.div_lt_iff_lt_mul (Draw.widths 0 (by decide)).1
  rw [q,if_congr cond rfl rfl] at p'
  have keep := a.trans b
  split at p'
  · rename_i lt
    obtain ⟨v,g,pv,y,vr⟩ := target p' (keep.frame.trans base)
    rw [q',q,keep.mem] at pv
    have hand := keep.trans y
    split at pv
    · rename_i eq
      exact ⟨_,_,_,(e.trans f).trans g,by omega,hand,
        Or.inr ⟨⟨lt,eq⟩,pv,vr.trans (r'.trans r)⟩⟩
    · rename_i ne
      obtain ⟨w,j,ww,save,zero⟩ := miss pv
      rw [hand.link] at ww
      exact ⟨_,_,_,((e.trans f).trans g).trans j,by omega,hand.trans save,
        Or.inl ⟨fun hm => ne hm.2,ww,zero⟩⟩
  · rename_i bad
    obtain ⟨w,j,ww,save,zero⟩ := miss p'
    rw [keep.link] at ww
    exact ⟨_,_,_,(e.trans f).trans j,by omega,keep.trans save,
      Or.inl ⟨fun hm => bad hm.1,ww,zero⟩⟩

/-! HT0 signer offer from the first HASH answer to a miss return or to
the screen entry, with the actual 21 digits in memory. -/

open Uniform2752.CountScreen

variable {r : Nat}

theorem digits_eq (r : Nat) :
    digits (selected r).1 (selected r).2 = unrank (layer 0) r := by
  unfold unrank
  rw [widths_zero]
  rfl

theorem decoded (body : Half) (p : s.pc = 0x221c) (tab : Table s)
    (v : pair s = r) (h : r < newNX 0) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 3074 + 20*(selected r).1 ∧
      Filled (s.setReg .x31 (s.getReg .x1)) t ∧ Output t (unrank (layer 0) r) := by
  obtain ⟨u,e,pu,row,link,base,mem⟩ := start p tab
  rw [v] at row
  obtain ⟨w,_,_,f,le,pw,a,endRow,div⟩ := search pu row h
  obtain ⟨hj,lt,_⟩ := selected_spec h
  obtain ⟨x,_,_,g,lg,px,b,regs⟩ := splitDiv pw endRow div hj lt
  have keep := a.trans b
  obtain ⟨t,_,_,j,lj,z,out⟩ := calls body px (keep.table row.tab) regs hj lt
  rw [digits_eq] at out
  exact ⟨_,_,_,((e.trans f).trans g).trans j,by omega,
    ⟨z.pc,z.returnPC,z.frame.trans (keep.frame.trans base),
      z.link.trans (keep.link.trans link),z.finish,z.remaining,
      fun i hi => (z.mem i hi).trans ((keep.mem i).trans (mem i))⟩,out⟩

/-- Tie the answer words to the argument of the reference draw. -/
theorem reply {a : BitVec 256} (stored : ∀ j : Nat, j < 4 →
    s.getMem (BitVec.ofNat 64 (0x4040 + 8*j)) = a.extractLsb' (64*j) 64) :
    input s = Draw.read a := by
  exact congrArg₂ (fun l m => Draw.assemble l m (s.getMem 0x4050))
    (stored 0 (by decide)) (stored 1 (by decide)) |>.trans
      (congrArg (Draw.assemble (a.extractLsb' 0 64) (a.extractLsb' 64 64))
        (stored 2 (by decide)))

/-- Reaching the screen agrees with the cutoff and carry of the
reference decoder. The branching decision does not inspect the rank. -/
theorem match_iff (s : MachineState) :
    Match s ↔ ∃ e, Draw.decode 0 (input s) = some e ∧
      e.carry = (s.getMem 0x18f0).toNat ∧ e.index = rank s ∧
      e.word = unrank (layer 0) (rank s) := by
  rw [Draw.decode_eq (by decide)]
  by_cases hc : (input s).toNat < Draw.cutoff 0
  · simp [Match,hc,quotient,rank]
  · simp [Match,hc]

theorem run (body : Half) (p : s.pc = 0x2134) (src : s.getReg .x12 = 0x4040)
    (base : s.getReg .x2 = 0x18d0) (tab : Table s) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 11847 ∧ t.getReg .x2 = 0x18d0 ∧
      ((¬Match s ∧ c ≤ 73 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x10 = 0 ∧
        (∀ a, t.getMem a = s.getMem a)) ∨
       (Match s ∧ c ≤ 3147 + 20*(selected (rank s)).1 ∧
        Filled (s.setReg .x31 (s.getReg .x1)) t ∧
        Output t (unrank (layer 0) (rank s)))) := by
  obtain ⟨u,d,c,e,le,keep,miss|hit⟩ := gate p src base
  · exact ⟨_,_,_,e,by omega,keep.frame.trans base,Or.inl
      ⟨miss.1,le,miss.2.1,keep.link,miss.2.2,keep.mem⟩⟩
  have hu : Table u := by
    intro k hk i hi
    rw [keep.mem]
    exact tab k hk i hi
  have small : rank s < newNX 0 := Nat.mod_lt _ (Draw.widths 0 (by decide)).1
  have bound := (selected_spec small).1
  obtain ⟨t,k,m,f,lf,z,out⟩ := decoded body hit.2.1 hu hit.2.2 small
  have x2 : t.getReg .x2 = s.getReg .x2 :=
    (show t.getReg .x2 = u.getReg .x2 from z.frame).trans keep.frame
  have x31 : t.getReg .x31 = s.getReg .x1 :=
    (show t.getReg .x31 = u.getReg .x1 from z.link).trans keep.link
  exact ⟨_,_,_,e.trans f,by omega,x2.trans base,Or.inr ⟨hit.1,by omega,
    ⟨z.pc,z.returnPC,x2,x31,z.finish,z.remaining,
      fun a ha => (z.mem a ha).trans (keep.mem a)⟩,out⟩⟩

/-- Apply the verified shared decoder to both halves. -/
theorem execute (p : s.pc = 0x2134) (src : s.getReg .x12 = 0x4040)
    (base : s.getReg .x2 = 0x18d0) (tab : Table s) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 11847 ∧ t.getReg .x2 = 0x18d0 ∧
      ((¬Match s ∧ c ≤ 73 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x10 = 0 ∧
        (∀ a, t.getMem a = s.getMem a)) ∨
       (Match s ∧ c ≤ 3147 + 20*(selected (rank s)).1 ∧
        Filled (s.setReg .x31 (s.getReg .x1)) t ∧
        Output t (unrank (layer 0) (rank s)))) :=
  run HalfDecode.decode p src base tab

end Alias29.U2752.Signer.OfferZero
