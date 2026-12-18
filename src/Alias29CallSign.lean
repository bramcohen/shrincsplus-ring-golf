import Alias29CallSetup
namespace Alias29.Images.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot Digest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 90000
set_option maxRecDepth 3000

theorem unaffected (s : MachineState) (r a : Word) (h : a.toNat < 4192 ∨ 4256 ≤ a.toNat) :
    saved s r a = s.mem a := by
  have e (x : Word) (lo : 4192 ≤ x.toNat) (hi : x.toNat < 4256) : a ≠ x :=
    fun hx => by rw [hx] at h;omega
  have h0 := e 4192 (by decide) (by decide)
  have h1 := e 4200 (by decide) (by decide)
  have h2 := e 4240 (by decide) (by decide)
  have h3 := e 4248 (by decide) (by decide)
  unfold saved
  split <;> simp only [inject,salt,if_neg h0,if_neg h1,if_neg h2,if_neg h3]

def High (s t : MachineState) (n : Nat) :=
  ∀ a : Word, n ≤ a.toNat → t.getMem a = s.getMem a
theorem High.keep {s t : MachineState} {b n : Nat} {xs : List Byte}
    (hm : High s t n) (hs : At s b xs) (hl : n+8 ≤ b) (hu : b+xs.length < 2^64) :
    At t b xs := by
  intro i hi
  rw [←hs i hi]
  unfold MachineState.getByte
  rw [hm _ (by rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)]
theorem High.alpha {s t : MachineState} {n : Nat} (hm : High s t n)
    (hs : At s 16760832 alphabet) (hn : n ≤ 4256) : At t 16760832 alphabet :=
  hm.keep hs (by omega) (by simp only [alphabet,List.length_append,unpack_len];decide)
theorem High.ro {s t : MachineState} {n : Nat} (hm : High s t n)
    (hs : At s 16775792 Images.ro) (hn : n ≤ 4256) : At t 16775792 Images.ro :=
  hm.keep hs (by omega) (by rw [Images.ro,unpack_len];decide)
theorem savedWords {s t : MachineState} {a : BitVec 256} {r : Word}
    (hm : t.mem = saved s r) (h : Check.Words s a) : Check.Words t a := by
  unfold Check.Words MachineState.getMem at h ⊢
  rw [hm,unaffected _ _ _ (by decide),unaffected _ _ _ (by decide),
      unaffected _ _ _ (by decide),unaffected _ _ _ (by decide)]
  exact h

def Outside (s t : MachineState) :=
  ∀ a : Word, (a.toNat < 4096 ∨ (4384 ≤ a.toNat ∧ a.toNat < 5120) ∨ 5168 ≤ a.toNat) →
    t.getMem a = s.getMem a

def Signed (s t : MachineState) (x : Accepted) :=
  t.pc = 5056#64 ∧ t.getReg .x18 = s.getReg .x18 ∧
  t.getReg .x24 = BitVec.ofNat 64 (Fields.coord x).2.2.2.val ∧
  t.getReg .x25 = BitVec.ofNat 64 (Fields.coord x).2.2.1.val ∧
  stable t = stable s ∧ Outside s t ∧ t.mem = Fields.physical (saved s (BitVec.ofNat 64 (Fields.coord x).2.2.2.val)) x
theorem kept {v t : MachineState} (h : Fields.Returned v t) :
    t.getReg .x18 = v.getReg .x18 ∧ t.getReg .x24 = v.getReg .x24 ∧ t.getReg .x25 = v.getReg .x25 := by
  have he := h.2
  simp only [Fields.tracked,Prod.mk.injEq] at he
  tauto

theorem sign {s : MachineState} {a : BitVec 256} (g : good (limbs (answer a)))
    (hp : s.pc = Sign.PC_hot_live) (h : Check.Words s a) (h21 : s.getReg .x21 = 4992#64)
    (ha : At s 16760832 alphabet) (hr : At s 16775792 ro) :
    ∃ k c t, Steps Sign.image s k c t ∧ k ≤ c ∧ c ≤ 541 ∧ Signed s t ⟨answer a,g⟩ := by
  have h4 := run4 s hp True.intro
  obtain ⟨k,c,u,r,hk,hc,hm,ht,hu,out⟩ :=
    Check.sign (s:=st4 s) (a:=a) rfl (saveAt rfl hr) (saveWords rfl h)
  have h5 := run5 u (hu.trans (by change 4952#64 &&& ~~~1#64 = _;decide)) True.intro
  have hinput := Fields.ofCheck g out
  rw [Check.expected,dif_pos g] at out
  have o : u.getReg .x10 = 1#64 := out.1
  have pc : (st5 u).pc = if u.getReg .x10 == 0#64 then 5204#64 else 4956#64 := rfl
  rw [o] at pc
  simp only [Check.tracked,Prod.mk.injEq] at ht
  have es0 : stable u = stable s := by
    change stable u = stable (st4 s)
    simp only [stable,Prod.mk.injEq]
    tauto
  have e21 : u.getReg .x21 = s.getReg .x21 := by change u.getReg .x21 = (st4 s).getReg .x21;tauto
  have e18 : u.getReg .x18 = s.getReg .x18 := by change u.getReg .x18 = (st4 s).getReg .x18;tauto
  have e8 : u.getReg .x8 = s.getReg .x8 := by change u.getReg .x8 = (st4 s).getReg .x8;tauto
  have e9 : u.getReg .x9 = s.getReg .x9 := by change u.getReg .x9 = (st4 s).getReg .x9;tauto
  obtain ⟨j,v,p,hj,pcv,hra,ec,ey,er,ei,ea,eb,es,em⟩ := prep _ pc (e21.trans h21)
  have inp : Fields.Inputs v ⟨answer a,g⟩ :=
    ⟨ec.trans hinput.1,ey.trans hinput.2.1,er.trans hinput.2.2⟩
  have savedEq : v.mem = saved s (BitVec.ofNat 64 (Fields.coord ⟨answer a,g⟩).2.2.2.val) := by
    change v.mem = saved u (u.getReg .x12) at em
    change u.mem = s.mem at hm
    rw [em,hinput.2.2]
    unfold saved salt MachineState.getMem
    rw [hm,e18,e8,e9]
  have high : High s v 4256 := fun x hx =>
    (congrFun savedEq x).trans (unaffected _ _ x (Or.inr hx))
  obtain ⟨t,hf,hret,hpres,hmem⟩ := Fields.run Sections.sign_CODE_decode_hmsg_fields_at pcv
    (savedWords savedEq h) g inp (high.alpha ha (by decide)) (high.ro hr (by decide))
  have est : stable t = stable v := by
    have hh := hret.2
    simp only [Fields.tracked,stable,Prod.mk.injEq] at hh ⊢
    tauto
  have clear : Outside s t := by
    intro a ha
    exact (hpres _ (by unfold Fields.Outside;omega)).trans
      ((congrFun savedEq a).trans (unaffected _ _ a (by omega)))
  obtain ⟨hi,h24,h25⟩ := kept hret
  refine ⟨_,_,_,(((h4.trans r).trans h5).trans p).trans hf,by omega,by omega,?_⟩
  exact ⟨hret.1.trans (by rw [hra];decide),hi.trans (ei.trans e18),
    h24.trans (ea.trans hinput.2.2),h25.trans (eb.trans hinput.2.1),
    est.trans (es.trans es0),clear,hmem.trans (congrArg (fun m => Fields.physical m _) savedEq)⟩
#print axioms sign
end Alias29.Images.Caller
