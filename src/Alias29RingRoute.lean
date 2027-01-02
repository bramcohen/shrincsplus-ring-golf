import Alias29RingBlocks
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 380000
set_option maxRecDepth 4200
section
def next (x y : Word) := (x <<< (1:Nat)) + (y &&& 1)
def reduce (x : Word) := if x.ult 2049#64 then x else x - 2049#64
def right (s : MachineState) := next (s.getReg .x6) (s.getReg .x7)

theorem dropO (s : MachineState) (hp : s.pc = pc 41) (w : s.getReg .x23 = 2049#64) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 2 ∧ t.pc = pc 43 ∧
      t.getReg .x6 = reduce (s.getReg .x6) ∧ RegsPreserved [.x6] s t ∧ t.mem = s.mem := by
  have h := run 41 1 condO (by decide) s hp trivial
  have p : (condO.res.toState s).pc = if (s.getReg .x6).ult (s.getReg .x23) then pc 43 else pc 42 := rfl
  rw [w] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,_,h,by decide,p,rfl,SymState.regsPreserved rfl s _,rfl⟩
  next e =>
    rw [if_neg e] at p
    have h' := run 42 1 reduceO (by decide) _ p trivial
    refine ⟨_,_,h.trans h',by decide,rfl,?_,?_,rfl⟩
    · change s.getReg .x6 - s.getReg .x23 = _
      rw [w]
    · intro r hr
      have eq : RegsPreserved [.x6] (condO.res.toState s) (reduceO.res.toState (condO.res.toState s)) :=
        SymState.regsPreserved rfl _ _
      exact (eq r hr).trans ((show RegsPreserved [.x6] s (condO.res.toState s) from SymState.regsPreserved rfl _ _) r hr)

def clob := [Reg.x6,.x7,.x26,.x27]
theorem dropS (s : MachineState) (hp : s.pc = pc 34) (w : s.getReg .x23 = 2049#64) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 7 ∧ t.pc = pc 41 ∧
      t.getReg .x6 = right s ∧ t.getReg .x7 = s.getReg .x7 >>> (1 : Nat) ∧
      t.getReg .x26 = s.getReg .x7 &&& 1 ∧ t.getReg .x27 = reduce (right s ^^^ 1) ∧
      RegsPreserved clob s t ∧ t.mem = s.mem := by
  have h := run 34 6 turn (by decide) s hp trivial
  have p : (turn.res.toState s).pc = if (right s ^^^ 1).ult (s.getReg .x23) then pc 41 else pc 40 := rfl
  rw [w] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,_,h,by decide,p,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl s _,rfl⟩
  next e =>
    rw [if_neg e] at p
    have h' := run 40 1 reduceS (by decide) _ p trivial
    refine ⟨_,_,h.trans h',by decide,rfl,rfl,rfl,rfl,?_,?_,rfl⟩
    · change (right s ^^^ 1) - s.getReg .x23 = _
      rw [w]
    · intro r hr
      have eq : RegsPreserved clob (turn.res.toState s) (reduceS.res.toState (turn.res.toState s)) :=
        SymState.regsPreserved rfl _ _
      exact (eq r hr).trans ((show RegsPreserved clob s (turn.res.toState s) from SymState.regsPreserved rfl _ _) r hr)

#print axioms dropO
#print axioms dropS
end

section
def addr (i : Nat) : Word := BitVec.ofNat 64 (5184+8*i)
def capAt (i : Nat) : Word := BitVec.ofNat 64 (0xfffd38+i)
def digitAt (i : Nat) : Word := BitVec.ofNat 64 (5120+i)
def mix (old x y b : Word) :=
  replaceByte (replaceHalfword (replaceHalfword old 0 (x.truncate 16)) 1 (y.truncate 16)) 4 (b.truncate 8)
def packed (old x y b : Word) (c d : BitVec 8) := replaceByte (replaceByte (mix old x y b) 5 c) 6 d
def ready (s : MachineState) (i : Nat) := s.getReg .x8 = addr i ∧ s.getReg .x9 = BitVec.ofNat 64 i ∧
    s.getReg .x10 = 4096#64 ∧ s.getReg .x24 = 0xfffd38#64 ∧ s.getReg .x25 = 46#64
theorem aligned (i : Nat) (hi : i < 46) : (addr i).toNat % 8 = 0 := by
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 5184+8*i < 2^64 by omega)];omega
theorem valid (i : Nat) (hi : i < 46) (a : Word) (w : Nat) (h : a.toNat < 8)
    (hw : w = 1 ∨ w = 2 ∧ a.toNat%2 = 0) : accessValid (addr i + a) w = true := by
  apply accessValid_of_nat <;> rw [addr,BitVec.toNat_add,BitVec.toNat_ofNat]
  · unfold MEMORY_BYTES;omega
  · rcases hw with rfl|⟨rfl,_⟩ <;> omega

theorem diff {i : Nat} (hi : i < 46) (x : Word) (f : x = capAt i ∨ x = digitAt i) :
    alignToDword x ≠ addr i := by
  intro he
  have hh := congrArg BitVec.toNat he
  rw [alignToDword_toNat,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 5184+8*i < 2^64 by omega)] at hh
  rcases f with rfl|rfl <;> simp only [digitAt,capAt,BitVec.toNat_ofNat] at hh
  · rw [Nat.mod_eq_of_lt (show 16776504+i < 2^64 by omega)] at hh;omega
  · rw [Nat.mod_eq_of_lt (show 5120+i < 2^64 by omega)] at hh;omega

theorem cut8 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]
theorem store {i : Nat} (s : MachineState) (hi : i < 46) (r : ready s i) (hp : s.pc = pc 43) :
    ∃ t, Steps Sign.image s 12 12 t ∧ t.pc = (if i+1 < 46 then pc 34 else pc 55) ∧
      ready t (i+1) ∧ RegsPreserved [.x8,.x9,.x27] s t ∧
      ∀ a, t.getMem a = if a = addr i then packed (s.getMem a) (s.getReg .x6)
          (s.getReg .x27) (s.getReg .x26) (s.getByte (capAt i)) (s.getByte (digitAt i))
        else s.getMem a := by
  obtain ⟨a,b,c,d,e⟩ := r
  have h := run 43 4 save (by decide) s hp (by
    simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a,aligned i hi,true_and]
    repeat' first | constructor | exact valid i hi _ _ (by decide) (by decide))
  let u := save.res.toState s
  have p : u.getReg .x27 = capAt i := by
    change s.getReg .x24 + s.getReg .x9 = _
    rw [d,b,capAt,BitVec.ofNat_add]
  have j := readC u rfl (by rw [p,add_zero];apply accessValid_of_nat <;> simp only [capAt,BitVec.toNat_ofNat,MEMORY_BYTES] <;> omega)
  have k := run 48 2 saveC (by decide) _ (show (read u 0).pc = pc 48 from rfl) (by
    have eq : (read u 0).getReg .x8 = addr i := a
    simp only [Result.obligs,saveC.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,eq,aligned i hi,true_and]
    exact valid i hi _ _ (by decide) (by decide))
  let v := saveC.res.toState (read u 0)
  have q : v.getReg .x27 + 1024 = digitAt i := by
    change s.getReg .x10 + s.getReg .x9 + 1024 = _
    rw [b,c,add_right_comm,digitAt,BitVec.ofNat_add]
    rfl
  have l := readD v rfl (by rw [q];apply accessValid_of_nat <;> simp only [digitAt,BitVec.toNat_ofNat,MEMORY_BYTES] <;> omega)
  have m := run 51 4 saveD (by decide) _ (show (read v 1024).pc = pc 51 from rfl) (by
    have eq : (read v 1024).getReg .x8 = addr i := a
    simp only [Result.obligs,saveD.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,eq,aligned i hi,true_and]
    exact valid i hi _ _ (by decide) (by decide))
  refine ⟨_,(((h.trans j).trans k).trans l).trans m,?_,?_,?_,?_⟩
  · change (if (s.getReg .x9+1#64).ult (s.getReg .x25) then pc 34 else pc 55) = _
    simp only [b,e,BitVec.ult,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    split <;> split <;> first | rfl | omega
  · refine ⟨?_,?_,c,d,e⟩
    · change s.getReg .x8 + 8#64 = _
      rw [a,addr,addr,show 5184+8*(i+1) = 5184+8*i+8 by omega,BitVec.ofNat_add (x:=5184+8*i)]
    · change s.getReg .x9 + 1#64 = _
      rw [b,BitVec.ofNat_add]
  · intro r hr
    cases r <;> first | rfl | exact False.elim (hr (by decide))
  · have w (z) : u.getMem z = if z = addr i then mix (s.getMem z) (s.getReg .x6) (s.getReg .x27) (s.getReg .x26) else s.getMem z := by
      change (if z = s.getReg .x8 + 0#64 then mix (s.getMem (s.getReg .x8)) (s.getReg .x6) (s.getReg .x27) (s.getReg .x26) else s.getMem z) = _
      rw [a,BitVec.add_zero]
      split
      · next he => rw [he]
      · rfl
    have l1 : (read u 0).getReg .x27 = (s.getByte (capAt i)).zeroExtend 64 := by
      change (u.getByte (u.getReg .x27 + 0)).zeroExtend 64 = _
      rw [p,add_zero,MachineState.getByte,w,if_neg (diff hi _ (Or.inl rfl))];rfl
    have w' (z) : v.getMem z = if z = addr i then replaceByte (u.getMem z) 5 (s.getByte (capAt i)) else u.getMem z := by
      change (if z = s.getReg .x8 + 0#64 then replaceByte (u.getMem (s.getReg .x8)) 5 (((read u 0).getReg .x27).truncate 8) else u.getMem z) = _
      rw [a,BitVec.add_zero,l1,cut8]
      split
      · next he => rw [he]
      · rfl
    have l2 : (read v 1024).getReg .x27 = (s.getByte (digitAt i)).zeroExtend 64 := by
      change (v.getByte (v.getReg .x27 + 1024)).zeroExtend 64 = _
      rw [q,MachineState.getByte,w',if_neg (diff hi _ (Or.inr rfl)),w,if_neg (diff hi _ (Or.inr rfl))];rfl
    intro z
    change (if z = s.getReg .x8 + 0#64 then replaceByte (v.getMem (s.getReg .x8)) 6 (((read v 1024).getReg .x27).truncate 8) else v.getMem z) = _
    rw [a,BitVec.add_zero,l2,cut8]
    split
    · next he => rw [he,w',if_pos rfl,w,if_pos rfl];rfl
    · next he => rw [w',if_neg he,w,if_neg he]
#print axioms store
end

def tailAt (s : MachineState) : Nat → Word
  | 0 => s.getReg .x7
  | i+1 => tailAt s i >>> (1:Nat)
def own (s : MachineState) : Nat → Word
  | 0 => s.getReg .x6
  | i+1 => reduce (next (own s i) (tailAt s i))
def sib (s : MachineState) (i : Nat) := reduce (next (own s i) (tailAt s i) ^^^ 1)
def item (s : MachineState) (i : Nat) :=
  packed (s.getMem (addr i)) (own s (i+1)) (sib s i) (tailAt s i &&& 1)
    (s.getByte (capAt i)) (s.getByte (digitAt i))
def marks := [Reg.x6,.x7,.x8,.x9,.x26,.x27]
structure Row (s : MachineState) (i : Nat) (t : MachineState) : Prop where
  p : t.pc = if i < 46 then pc 34 else pc 55
  r : ready t i
  w : t.getReg .x23 = 2049#64
  x : t.getReg .x6 = own s i
  y : t.getReg .x7 = tailAt s i
  regs : RegsPreserved marks s t
  saved : ∀ j, j < i → t.getMem (addr j) = item s j
  other : ∀ a, (∀ j, j < i → a ≠ addr j) → t.getMem a = s.getMem a

theorem fresh {i j : Nat} (hi : i < 46) (hj : j < i) : addr j ≠ addr i := by
  apply FieldTree.Pre.ofNat_ne (by omega) (by omega) (by omega)

theorem byte {i : Nat} {s t : MachineState} (h : Row s i t) (hi : i < 46) (a : Word)
    (ha : a = capAt i ∨ a = digitAt i) : t.getByte a = s.getByte a := by
  rw [MachineState.getByte,h.other]
  · rfl
  intro j hj e
  have g := congrArg BitVec.toNat e
  rw [alignToDword_toNat,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 5184+8*j < 2^64 by omega)] at g
  rcases ha with rfl|rfl <;> simp only [digitAt,capAt,BitVec.toNat_ofNat] at g
  · rw [Nat.mod_eq_of_lt (show 16776504+i < 2^64 by omega)] at g;omega
  · rw [Nat.mod_eq_of_lt (show 5120+i < 2^64 by omega)] at g;omega
theorem step {i : Nat} {s t : MachineState} (h : Row s i t) (hi : i < 46) :
    ∃ u j, Steps Sign.image t j j u ∧ j ≤ 21 ∧ Row s (i+1) u := by
  obtain ⟨a,l,ea,la,pa,x,y,z,b,ra,ma⟩ := dropS t (h.p.trans (if_pos hi)) h.w
  obtain ⟨c,k,ec,lc,pk,o,rc,mc⟩ := dropO a pa ((ra _ (by decide)).trans h.w)
  have f : RegsPreserved clob t c := by
    intro r hr
    exact (rc r (by simp only [clob,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢;tauto)).trans (ra r hr)
  obtain ⟨t1,t2,t3,t4,t5⟩ := h.r
  have r : ready c i := ⟨(f _ (by decide)).trans t1,(f _ (by decide)).trans t2,(f _ (by decide)).trans t3,
    (f _ (by decide)).trans t4,(f _ (by decide)).trans t5⟩
  obtain ⟨u,es,pu,ru,gu,mu⟩ := store c hi r pk
  have mem (q) : c.getMem q = t.getMem q := by rw [MachineState.getMem,mc,ma];rfl
  have byt (q) : c.getByte q = t.getByte q := by rw [MachineState.getByte,mem];rfl
  have xn : c.getReg .x6 = own s (i+1) := by rw [o,x,right,h.x,h.y,own]
  refine ⟨_,_,(ea.trans ec).trans es,by omega,pu,ru,(gu _ (by decide)).trans ((f _ (by decide)).trans h.w),
    (gu _ (by decide)).trans xn,?_,?_,?_,?_⟩
  · rw [gu _ (by decide),rc _ (by decide),y,h.y,tailAt]
  · intro r hr
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at hr
    exact (gu r (by simp only [List.mem_cons,List.not_mem_nil,or_false];tauto)).trans
      ((f r (by simp only [clob,List.mem_cons,List.not_mem_nil,or_false];tauto)).trans
        (h.regs r (by simp only [marks,List.mem_cons,List.not_mem_nil,or_false];tauto)))
  · intro j hj
    rw [mu]
    by_cases eq : j = i
    · subst j
      rw [if_pos rfl,mem,h.other _ (fun m hm => (fresh hi hm).symm),xn,rc .x27 (by decide),b,
        rc .x26 (by decide),z,right,h.x,h.y,byt,byt,byte h hi _ (.inl rfl),byte h hi _ (.inr rfl)]
      rfl
    · rw [if_neg (fresh hi (by omega)),mem,h.saved _ (by omega)]
  · intro a ha
    rw [mu,if_neg (ha i (by omega)),mem,h.other _ (fun j hj => ha j (by omega))]

theorem forward {s : MachineState} (hp : s.pc = pc 34) (r : ready s 0) (w : s.getReg .x23 = 2049#64)
    (i : Nat) (hi : i ≤ 46) :
    ∃ u j, Steps Sign.image s j j u ∧ j ≤ 21*i ∧ Row s i u := by
  induction i with
  | zero => exact ⟨s,0,Steps.refl _,by decide,hp,r,w,rfl,rfl,fun _ _ => rfl,fun _ e => False.elim (by omega),fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨u,j,a,b,c⟩ := ih (by omega)
    obtain ⟨v,k,d,e,f⟩ := step c hi
    exact ⟨_,_,a.trans d,by omega,f⟩
#print axioms forward
end Alias29.Images.Ring
