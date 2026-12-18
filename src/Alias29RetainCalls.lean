import Alias29RetainSlots
namespace Alias29.Images.Tree.Retain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp FieldTree
open SparseAt (addr)
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 175000
variable {m : Mode} {sk : SecretKey} {s t u : MachineState} {i : Nat} {xs : List Value}
theorem skip (h : Inv m sk s t i xs) (pc : t.pc = pos m 20) (hi : i < 412) (nz : i%12 ≠ 0) :
    ∃ u, Steps m.image t 3 6 u ∧ u.pc = pos m 33 ∧ Inv m sk s u i xs ∧
      u.getReg .x23 = t.getReg .x23 ∧ CoeffSame t u ∧ Same i t u := by
  obtain ⟨u,k,p,r,_,e⟩ := trA_spec m t pc h.regs (by omega)
  rw [if_neg nz] at p
  exact ⟨u,k,p,h.eqMem (h.regs.keep r (by decide)) e,r _ (by decide),fun a _ _ => e a,fun a _ _ => e a⟩

theorem coef (h : Inv m sk s t i xs) (pc : t.pc = pos m 20) (hi : i < 412) (z : i%12 = 0) :
    ∃ u, Steps m.image t 13 22 u ∧ CoefCall m i u ∧ Inv m sk s u i xs ∧ Same i t u := by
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
    ⟨rfl,rfl,l,o,(r3 .x12 (by decide)).trans g,n,ptr,sv⟩,h3.eqMem (regsCall h3.regs) (fun _ => rfl),fun a _ _ => (e3 a).trans ((e2 a).trans (e1 a))⟩

theorem leaf (h : Inv m sk s t i xs) (pc : t.pc = pos m 33) (hi : i < 412)
    (ptr : t.getReg .x23 = coefBufA) :
    ∃ u, Steps m.image t 11 11 u ∧ LeafCall m i u ∧ Inv m sk s u i xs ∧ CoeffSame t u ∧ Same i t u := by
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
    fun a _ _ => (e3 a).trans ((e2 a).trans (e1 a)),
    fun a _ _ => (e3 a).trans ((e2 a).trans (e1 a))⟩
theorem place (h : Inv m sk s t i xs) (hi : i < 412) (pc : t.pc = pos m 51) :
    ∃ u, Steps m.image t 26 26 u ∧ u.pc = nextPC m (i+1) ∧
      Inv m sk s u (i+1) (xs++[value t]) ∧ CoeffSame t u ∧ u.getReg .x23 = t.getReg .x23 ∧ Same (i+1) t u := by
  obtain ⟨_,_,_,a,b,c,_⟩ := m.feasible
  obtain ⟨t1,k1,p1,r1,m1,ii,dd,x,y,z⟩ := trR_spec m t pc h.regs (topRow h.data.metadata) a c
  have k2 := jump56 (m:=m) (s:=t1) p1
  let t2 := callSite m 56 m.leaf_pos t1
  obtain ⟨t3,k3,i3,d3,p3,r3,m3⟩ := leafPos_spec (leafPosAt m) t2 rfl 3 i (by decide) hi ii dd
  replace p3 : t3.pc = pos m 57 := p3.trans (by change pos m 57 &&& ~~~1#64 = _;cases m <;> decide)
  have eq : ∀ a, t3.getMem a = t.getMem a := fun a => (m3 a (by simp)).trans (m1 a)
  have r := h.regs.keep r1 (by decide)
  have r' : Regs m i t2 := ⟨r.r2,r.r8,r.r9,r.r18,r.r19,r.r20,r.r21,r.r22⟩
  have h3 := h.move (r'.keep r3 (by decide)) (fun a _ => eq a) (fun a _ _ => eq a)
  have sh : shallow 3 i ≤ htHeight 3 := by unfold shallow;split <;> decide
  obtain ⟨t4,k4,p4,r4,m4,inc,hx,hy,hz⟩ := trS_spec m t3 p3 h3.regs (topRow h3.data.metadata)
    a b c (by decide) (by decide) (lt_trans (range hi).2 (by decide)) (by decide) sh (by omega) (by decide) i3 d3
  have regs : Regs m (i+1) t4 :=
    ⟨(r4 _ (by decide)).trans h3.regs.r2,(r4 _ (by decide)).trans h3.regs.r8,
      (r4 _ (by decide)).trans h3.regs.r9,(r4 _ (by decide)).trans h3.regs.r18,
      (r4 _ (by decide)).trans h3.regs.r19,(r4 _ (by decide)).trans h3.regs.r20,
      (r4 _ (by decide)).trans h3.regs.r21,inc⟩
  have out : stored t4 i (value t) :=
    ⟨hx.trans ((r3 _ (by decide)).trans x),hy.trans ((r3 _ (by decide)).trans y),
      hz.trans ((r3 _ (by decide)).trans z)⟩
  obtain ⟨inv,cc⟩ := h3.place hi regs out m4
  refine ⟨_,((k1.trans k2).trans k3).trans k4,?_,inv,
    fun a ha hb => (cc a ha hb).trans (eq a),(r4 _ (by decide)).trans ((r3 _ (by decide)).trans (r1 .x23 (by decide))),?_⟩
  · rw [p4,nextPC]
    change m.base + (if i+1 < 412 then 0x50#64 else 0x118#64) = _
    split <;> rfl
  · intro q lo _
    refine Eq.trans ?_ (eq q)
    apply preservation m4
    have hq := (range hi).2
    unfold slot at hq
    omega
theorem searchStart (h : Inv m sk s t 412 xs) (pc : t.pc = pos m 70) :
    ∃ u, Steps m.image t 4 4 u ∧ SearchCall m u ∧ Inv m sk s u 412 xs ∧ Same 412 t u := by
  obtain ⟨a,b,c,_⟩ := m.feasible
  obtain ⟨v,k,p,r,e,f,hp,ind⟩ := trT_spec m t pc h.regs a c
  have g := jump73 (m:=m) (s:=v) p
  exact ⟨_,k.trans g,⟨rfl,rfl,f.trans h.profile,hp,ind⟩,
    h.eqMem (regsCall (h.regs.keep r (by decide))) e,fun a _ _ => e a⟩


#print axioms place
end
end Alias29.Images.Tree.Retain
