import Alias29TreeStep
import Alias29TreeStack
import Alias29TreeLeafPos
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxHeartbeats 190000
set_option maxRecDepth 4200
section
section
section
def field (i : Nat) (v : Word) :=
  ∀ j : Fin 8, (top[i+j.val]?).getD 0 = v.extractLsb' (8*j.val) 8

theorem metaWord {s : MachineState} {m : Mode} (h : At s m.metaPtr top) (i : Nat)
    (hi : i ≤ 120) (hal : i % 8 = 0) (v : Word) (e : field i v) :
    s.getMem (BitVec.ofNat 64 m.metaPtr + BitVec.ofNat 64 i) = v := by
  rw [←BitVec.ofNat_add]
  have mc : m.metaPtr%8=0 ∧ m.metaPtr+128<2^64 := by cases m <;> decide
  refine word64 _ _ _ (by omega) (by omega) ?_
  intro j hj
  have b : i+j < top.length := by rw [show top.length = 128 from unpack_len ..];omega
  rw [Nat.add_assoc,h _ b]
  have f := e ⟨j,hj⟩
  simp only [List.getElem?_eq_getElem b,Option.getD_some] at f
  exact f

theorem topRow {s : MachineState} {m : Mode} (h : At s m.metaPtr top) : MetaR s m.metaPtr 3 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change s.getMem (BitVec.ofNat 64 m.metaPtr) = 9#64
    simpa only [BitVec.add_zero,BitVec.ofNat_eq_ofNat] using
      metaWord h 0 (by decide) (by decide) 9 (by unfold field;decide +kernel)
  · exact metaWord h 8 (by decide) (by decide) 412 (by unfold field;decide +kernel)
  · exact metaWord h 24 (by decide) (by decide) 22 (by unfold field;decide +kernel)
  · exact metaWord h 32 (by decide) (by decide) 43 (by unfold field;decide +kernel)
  · exact metaWord h 104 (by decide) (by decide) 312 (by unfold field;decide +kernel)
  · exact metaWord h 112 (by decide) (by decide) 11744 (by unfold field;decide +kernel)

def Mode.frame (m : Mode) := m.sp-112
theorem Mode.feasible (m : Mode) : m.frame%8=0 ∧ 0x200000 ≤ m.frame ∧ m.frame+112 ≤ MEMORY_BYTES ∧
    m.metaPtr%8=0 ∧ 0x200000 ≤ m.metaPtr ∧ m.metaPtr+128 ≤ MEMORY_BYTES ∧
    m.frame+112 = m.sp ∧ m.frame+112 ≤ m.metaPtr ∧ m.frame+112 ≤ m.profilePtr := by
  cases m <;> decide

abbrev Regs (m : Mode) (i : Nat) (s : MachineState) :=
  TreeRegs s m.frame 3 0 327680 m.metaPtr (-1) (-1) i
def slot (i : Nat) := leafSlot 3 i
theorem slot_eq (i : Nat) : slot i = if i < 312 then 512+i else 256+(i-156) := by
  unfold slot leafSlot shallow leafIdx
  change 2 ^ (9 - (if 312 ≤ i then 1 else 0)) + (if 312 ≤ i then 156+(i-312) else i) = _
  split_ifs <;> omega
theorem range {i : Nat} (hi : i < 412) : 412 ≤ slot i ∧ slot i < 824 := by rw [slot_eq];split <;> omega
theorem distinct {i j : Nat} (hi : i < 412) (hj : j < 412) (h : slot i = slot j) : i = j := by
  rw [slot_eq,slot_eq] at h
  split_ifs at h <;> omega
#print axioms topRow
end

def fixedRange (m : Mode) (a : Word) := a.toNat < 80 ∨ (65536 ≤ a.toNat ∧ a.toNat < 262144) ∨
  (393216 ≤ a.toNat ∧ a.toNat < 423680) ∨ m.frame ≤ a.toNat
def Fixed (m : Mode) (s t : MachineState) := ∀ a, fixedRange m a → t.getMem a = s.getMem a
def Cells (s t : MachineState) := ∀ a : Word, 327680 ≤ a.toNat → a.toNat < 393216 → t.getMem a = s.getMem a
def CoeffSame (s t : MachineState) := ∀ a : Word, 23552 ≤ a.toNat → a.toNat < 24576 → t.getMem a = s.getMem a
abbrev Value := Word × Word × Word
def address (i : Nat) := 327680+32*slot i
def stored (s : MachineState) (i : Nat) (x : Value) :=
  s.getMem (BitVec.ofNat 64 (address i)) = x.1 ∧
  s.getMem (BitVec.ofNat 64 (address i)+8#64) = x.2.1 ∧
  s.getMem (BitVec.ofNat 64 (address i)+16#64) = x.2.2
def Leaves (s : MachineState) (xs : List Value) :=
  ∀ j, ∀ hj : j < xs.length, stored s j xs[j]

structure Inv (m : Mode) (sk : SecretKey) (s t : MachineState) (i : Nat) (xs : List Value) : Prop where
  regs : Regs m i t
  data : Static t sk m.metaPtr m.profilePtr
  signed : m = .sign → keep s t
  ret : t.getMem (BitVec.ofNat 64 m.frame) = m.ret
  profile : t.getMem (BitVec.ofNat 64 (m.frame+96)) = BitVec.ofNat 64 m.profilePtr
  len : xs.length = i
  bound : i ≤ 412
  leaves : Leaves t xs

variable {m : Mode} {sk : SecretKey} {s t u : MachineState} {i : Nat} {xs : List Value}

theorem start (h : Entry m sk s) :
    ∃ t, Steps m.image s 20 20 t ∧ t.pc = pos m 20 ∧ Inv m sk s t 0 [] := by
  obtain ⟨a,b,c,_,_,_,e,_,_⟩ := m.feasible
  have hsp := h.sp
  rw [← e] at hsp
  obtain ⟨t,st,pc,_,mem,r,save,p⟩ := trP_spec m s h.pc hsp a b c (l:=3) (tree:=0) (H:=327680)
    (M:=m.metaPtr) h.layer h.index h.heap h.left h.right h.mptr
  refine ⟨t,st,pc,r,?_,?_,(save (.x1,0) (by decide)).trans h.ret,p.trans h.pptr,rfl,by decide,?_⟩
  · have k : ∀ x : Word, x.toNat < m.frame ∨ m.frame+104 ≤ x.toNat → t.getMem x = s.getMem x :=
      preservation mem
    have seed : At t 0 (bytes sk) := by
      intro j hj
      rw [← h.args.seed j hj]
      unfold MachineState.getByte
      have l : (bytes sk).length = 32 := by simp [bytes]
      rw [k _ (.inl (by rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))]
    have high : Caller.High s t (m.frame+104) := fun a ha => k a (.inr ha)
    refine ⟨seed,high.keep h.args.metadata (by cases m <;> decide) ?_,
      high.keep h.args.masks (by cases m <;> decide) ?_⟩
    · rw [show top.length = 128 from unpack_len ..];cases m <;> decide
    · simp only [Tree.profile,ms,List.length_take,List.length_drop,unpack_len]
      cases m <;> decide
  · rintro rfl x hx
    apply preservation mem
    change x.toNat < 16736144 ∨ 16736248 ≤ x.toNat
    omega
  · intro j hj
    simp at hj

theorem Fixed.keepStatic (f : Fixed m t u) (h : Static t sk m.metaPtr m.profilePtr) :
    Static u sk m.metaPtr m.profilePtr := by
  have high : Caller.High t u m.frame := fun x hx => f x (Or.inr (Or.inr (Or.inr hx)))
  refine ⟨?_,high.keep h.metadata (by cases m <;> decide) ?_,high.keep h.masks (by cases m <;> decide) ?_⟩
  · intro j hj
    rw [← h.seed j hj]
    unfold MachineState.getByte
    have l : (bytes sk).length = 32 := by simp [bytes]
    rw [f _ (.inl (by rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))]
  · rw [show top.length = 128 from unpack_len ..];cases m <;> decide
  · simp only [Tree.profile,ms,List.length_take,List.length_drop,unpack_len]
    cases m <;> decide

theorem Inv.move (h : Inv m sk s t i xs) (r : Regs m i u) (f : Fixed m t u) (c : Cells t u) :
    Inv m sk s u i xs := by
  refine ⟨r,f.keepStatic h.data,?_,(f _ (by cases m <;> unfold fixedRange <;> decide)).trans h.ret,
    (f _ (by cases m <;> unfold fixedRange <;> decide)).trans h.profile,h.len,h.bound,?_⟩
  · intro e x hx
    exact (f x (by subst m; unfold fixedRange;change _ ∨ _ ∨ _ ∨ 16736144 ≤ x.toNat;omega)).trans (h.signed e x hx)
  · intro j hj
    have b := range (show j < 412 by have := h.len;have := h.bound;omega)
    have a := h.leaves j hj
    unfold stored address at *
    refine ⟨(c _ ?_ ?_).trans a.1,(c _ ?_ ?_).trans a.2.1,(c _ ?_ ?_).trans a.2.2⟩ <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega
#print axioms start
#print axioms Inv.move
end

variable {m : Mode} {sk : SecretKey} {s t u : MachineState} {i : Nat} {xs : List Value}

theorem Inv.place (h : Inv m sk s t i xs) (hi : i < 412) (r : Regs m (i+1) u)
    {v : Value} (out : stored u i v) (mem : MemEqOutside [(address i,address i+32)] t u) :
    Inv m sk s u (i+1) (xs++[v]) ∧ CoeffSame t u := by
  have b := range hi
  have f : Fixed m t u := by
    intro a ha
    apply preservation mem
    unfold fixedRange at ha
    unfold address
    have g := m.feasible.2.1
    omega
  refine ⟨⟨r,f.keepStatic h.data,?_,(f _ (by cases m <;> unfold fixedRange <;> decide)).trans h.ret,
    (f _ (by cases m <;> unfold fixedRange <;> decide)).trans h.profile,
      by rw [List.length_append,h.len];rfl,hi,?_⟩,?_⟩
  · intro e x hx
    exact (f x (by subst m;unfold fixedRange;change _ ∨ _ ∨ _ ∨ 16736144 ≤ x.toNat;omega)).trans (h.signed e x hx)
  · intro j hj
    by_cases q : j < xs.length
    · rw [List.getElem_append_left q]
      have ji : j < i := by rw [←h.len];exact q
      have bj := range (ji.trans hi)
      have neq : slot j ≠ slot i := fun e => (Nat.ne_of_lt ji) (distinct (ji.trans hi) hi e)
      have c := h.leaves j q
      unfold stored at *
      refine ⟨(preservation mem _ ?_).trans c.1,(preservation mem _ ?_).trans c.2.1,
        (preservation mem _ ?_).trans c.2.2⟩ <;> unfold address <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega
    · have eq : j = xs.length := by simp only [List.length_append,List.length_singleton] at hj;omega
      subst j
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self,List.getElem_cons_zero]
      rw [h.len]
      exact out
  · intro a ha hb
    apply preservation mem
    unfold address;omega

def value (s : MachineState) : Value := (s.getReg .x10,s.getReg .x11,s.getReg .x12)
def nextPC (m : Mode) (j : Nat) := if j < 412 then pos m 20 else pos m 70
theorem place (h : Inv m sk s t i xs) (hi : i < 412) (pc : t.pc = pos m 51) :
    ∃ u, Steps m.image t 26 26 u ∧ u.pc = nextPC m (i+1) ∧
      Inv m sk s u (i+1) (xs++[value t]) ∧ CoeffSame t u ∧ u.getReg .x23 = t.getReg .x23 := by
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
    fun a ha hb => (cc a ha hb).trans (eq a),(r4 _ (by decide)).trans ((r3 _ (by decide)).trans (r1 .x23 (by decide)))⟩
  rw [p4,nextPC]
  change m.base + (if i+1 < 412 then 0x50#64 else 0x118#64) = _
  split <;> rfl
#print axioms place
end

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
