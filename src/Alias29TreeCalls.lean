import Alias29TreePlace
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 3300
set_option maxHeartbeats 150000

structure CoefCall (m : Mode) (i : Nat) (t : MachineState) : Prop where
  pc : t.pc = m.coefs
  ret : t.getReg .x1 = pos m 33
  layer : t.getReg .x10 = 3
  tree : t.getReg .x11 = 0
  group : t.getReg .x12 = BitVec.ofNat 64 (i/12)
  size : t.getReg .x13 = 412
  ptr : t.getReg .x14 = coefBufA
  saved : t.getReg .x23 = coefBufA
structure LeafCall (m : Mode) (i : Nat) (t : MachineState) : Prop where
  pc : t.pc = m.ht_leaf
  ret : t.getReg .x1 = pos m 51
  layer : t.getReg .x10 = 3
  tree : t.getReg .x11 = 0
  idx : t.getReg .x12 = BitVec.ofNat 64 i
  output : t.getReg .x13 = 0
  len : t.getReg .x14 = 22
  width : t.getReg .x15 = 42
  coef : t.getReg .x16 = coefBufA
  saved : t.getReg .x23 = coefBufA

variable {m : Mode} {sk : SecretKey} {s t u : MachineState} {i : Nat} {xs : List Value}

theorem Inv.eqMem (h : Inv m sk s t i xs) (r : Regs m i u) (e : ∀ a, u.getMem a = t.getMem a) :
    Inv m sk s u i xs := h.move r (fun a _ => e a) (fun a _ _ => e a)
theorem regsCall {j : Nat} {b : Word} (r : Regs m i t) : Regs m i (callSite m j b t) :=
  ⟨r.r2,r.r8,r.r9,r.r18,r.r19,r.r20,r.r21,r.r22⟩

theorem skip (h : Inv m sk s t i xs) (pc : t.pc = pos m 20) (hi : i < 412) (nz : i%12 ≠ 0) :
    ∃ u, Steps m.image t 3 6 u ∧ u.pc = pos m 33 ∧ Inv m sk s u i xs ∧
      u.getReg .x23 = t.getReg .x23 ∧ CoeffSame t u := by
  obtain ⟨u,k,p,r,_,e⟩ := trA_spec m t pc h.regs (by omega)
  rw [if_neg nz] at p
  exact ⟨u,k,p,h.eqMem (h.regs.keep r (by decide)) e,r _ (by decide),fun a _ _ => e a⟩

theorem coef (h : Inv m sk s t i xs) (pc : t.pc = pos m 20) (hi : i < 412) (z : i%12 = 0) :
    ∃ u, Steps m.image t 13 22 u ∧ CoefCall m i u ∧ Inv m sk s u i xs := by
  obtain ⟨t1,k1,p1,r1,x6,e1⟩ := trA_spec m t pc h.regs (by omega)
  rw [if_pos z] at p1
  have h1 := h.eqMem (h.regs.keep r1 (by decide)) e1
  obtain ⟨t2,k2,p2,r2,e2,g,v⟩ := trB_spec m t1 p1 h1.regs (by omega) x6
  have neq : BitVec.ofNat 64 (i/12) ≠ rv64_divu (-1) 12#64 := by
    rw [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,show (rv64_divu (-1) 12#64).toNat = 1537228672809129301 by decide]
    omega
  rw [if_neg neq] at p2
  have h2 := h1.eqMem (h1.regs.keep r2 (by decide)) e2
  obtain ⟨_,_,_,a,_,c,_⟩ := m.feasible
  obtain ⟨t3,k3,p3,r3,e3,l,o,n,ptr,sv⟩ := trC_spec m t2 p2 h2.regs (topRow h2.data.metadata) a c v
  have h3 := h2.eqMem (h2.regs.keep r3 (by decide)) e3
  have k4 := jump32 (s:=t3) (m:=m) p3
  refine ⟨_,((k1.trans k2).trans k3).trans k4,
    ⟨rfl,rfl,l,o,(r3 .x12 (by decide)).trans g,n,ptr,sv⟩,h3.eqMem (regsCall h3.regs) (fun _ => rfl)⟩

theorem leaf (h : Inv m sk s t i xs) (pc : t.pc = pos m 33) (hi : i < 412)
    (ptr : t.getReg .x23 = coefBufA) :
    ∃ u, Steps m.image t 11 11 u ∧ LeafCall m i u ∧ Inv m sk s u i xs ∧ CoeffSame t u := by
  have neq : BitVec.ofNat 64 i ≠ -1 := by
    rw [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,show (-1 : Word).toNat = 2^64-1 by decide]
    omega
  obtain ⟨t1,k1,p1,r1,e1⟩ := trD_spec m t pc h.regs
  rw [if_neg neq] at p1
  have h1 := h.eqMem (h.regs.keep r1 (by decide)) e1
  obtain ⟨t2,k2,p2,r2,e2,out⟩ := trF_spec m t1 p1 h1.regs
  rw [if_neg neq] at p2
  have h2 := h1.eqMem (h1.regs.keep r2 (by decide)) e2
  obtain ⟨_,_,_,a,_,c,_⟩ := m.feasible
  obtain ⟨t3,k3,p3,r3,e3,l,o,n,len,w,sv⟩ := trH_spec m t2 p2 h2.regs (topRow h2.data.metadata) (by decide) a c
  have h3 := h2.eqMem (h2.regs.keep r3 (by decide)) e3
  have k4 := jump50 (s:=t3) (m:=m) p3
  have ptr2 := (r2 .x23 (by decide)).trans ((r1 _ (by decide)).trans ptr)
  exact ⟨_,((k1.trans k2).trans k3).trans k4,
    ⟨rfl,rfl,l,o,n,(r3 .x13 (by decide)).trans out,len,w,sv.trans ptr2,(r3 .x23 (by decide)).trans ptr2⟩,
    h3.eqMem (regsCall h3.regs) (fun _ => rfl),
    fun a _ _ => (e3 a).trans ((e2 a).trans (e1 a))⟩
#print axioms coef
#print axioms leaf
end Alias29.Images.Tree
