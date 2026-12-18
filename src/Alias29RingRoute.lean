import Alias29RingStore
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200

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
