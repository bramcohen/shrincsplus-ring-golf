import Alias29RingCapture
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
section
def SavedAt (s t : MachineState) (a : Nat) : Option Node → Prop
  | none => ∀ z : Word, a ≤ z.toNat → z.toNat < a+24 → t.getMem z = s.getMem z
  | some x => AtNode t a x
def Slot (a : Nat) := 8224 ≤ a ∧ a ≤ 9664 ∧ a%8 = 0
theorem Slot.ok {a : Nat} (h : Slot a) : Valid a := ⟨h.2.2,by have := h.2.1;omega⟩
theorem Slot.low {a : Nat} (h : Slot a) : a+24 < 2^64 := by have := h.2.1;omega

theorem SavedAt.same (s : MachineState) (a : Nat) : SavedAt s s a none := fun _ _ _ => rfl
theorem SavedAt.keep {s t : MachineState} {a : Nat} {x : Node}
    (ha : a+24 < 2^64) (h : SavedAt s t a none) (p : AtNode s a x) : AtNode t a x := by
  unfold AtNode NodeAt at *
  unfold SavedAt at h
  have eq (i : Nat) (hi : a ≤ i) (hj : i < a+24) : t.getMem (BitVec.ofNat 64 i) = s.getMem (BitVec.ofNat 64 i) := by
    apply h <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  rw [bv_ofNat_add,bv_ofNat_add] at p ⊢
  rw [eq _ (by omega) (by omega),eq (a+8) (by omega) (by omega),eq (a+16) (by omega) (by omega)]
  exact p

theorem SavedAt.comp {s t u : MachineState} {a : Nat} {x y : Option Node}
    (ha : a+24 < 2^64) (f : SavedAt s t a x) (g : SavedAt t u a y) :
    SavedAt s u a (y.or x) := by
  cases y
  · cases x
    · exact fun z l r => (g z l r).trans (f z l r)
    · exact SavedAt.keep ha g f
  · exact g

def slots (a : Nat) := [(4096,4192),(8192,8216),(a,a+24)]
structure Changes (s t : MachineState) (a : Nat) (x y : Option Node) : Prop where
  m : MemEqOutside (slots a) s t
  xok : SavedAt s t a x
  yok : SavedAt s t 8192 y
theorem Changes.comp {s t u : MachineState} {a : Nat} {x y w z : Option Node} (ha : Slot a)
    (f : Changes s t a x y) (g : Changes t u a w z) : Changes s u a (w.or x) (z.or y) :=
  ⟨fun r hr => (g.m r hr).trans (f.m r hr),SavedAt.comp ha.low f.xok g.xok,SavedAt.comp (by decide) f.yok g.yok⟩
theorem Changes.buf {s t : MachineState} {a : Nat} (ha : Slot a)
    (m : MemEqOutside Pk.hashBufRange s t) : Changes s t a none none := by
  have h := ha.1
  refine ⟨?_,?_,?_⟩
  · intro z hz
    exact m z (by simpa only [Pk.hashBufRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] using hz _ (List.mem_cons_self (a:=(4096,4192))))
  all_goals
    intro z l r
    apply m
    simp only [Pk.hashBufRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

def choose (x : Node) (u v : Word) := if u=v then some x else none
theorem writeChanges {s t u : MachineState} {a : Nat} {b g k : Word} {x : Node}
    (ha : Slot a) (f : Written s t a (k=b) x) (h : Written t u 8192 (k=g) x) :
    Changes s u a (choose x k b) (choose x k g) := by
  have l := ha.1
  have n : SavedAt t u a none := fun z hz _ => h.2 z (fun _ => .inr (by omega))
  have w : SavedAt s t 8192 none := fun z _ hz => f.2 z (fun _ => .inl (by omega))
  constructor
  · intro z hz
    rw [h.2 _ (fun _ => hz (8192,8216) (by simp [slots])),f.2 _ (fun _ => hz (a,a+24) (by simp [slots]))]
  · unfold choose
    split
    next e => exact SavedAt.keep ha.low n (f.1 e)
    next e => exact fun z hz h' => (n z hz h').trans (f.2 z (fun eb => False.elim (e eb)))
  · unfold choose
    split
    next e => exact h.1 e
    next e => exact fun z hz h' => (h.2 z (fun eb => False.elim (e eb))).trans (w z hz h')
#print axioms writeChanges
end

structure Info where
  hdr : Word
  base : Nat
  slot : Nat
  want : Word
  guard : Word
  bound : base + 35*256 < 2^64
  good : Slot slot

def Info.serial (p : Info) (n : Nat) := BitVec.ofNat 64 (p.base+256*n)
def Frame (p : Info) (s : MachineState) :=
  s.getReg .x4 = BitVec.ofNat 64 p.base ∧ s.getReg .x29 = p.want ∧
  s.getReg .x30 = BitVec.ofNat 64 p.slot ∧ s.getReg .x31 = p.guard
structure Live (p : Info) (s : MachineState) (w : Bool) (n : Nat) (x : Node) : Prop where
  f : Frame p s
  port : Port s p.hdr
  r : s.getReg .x3 = radix w
  id : s.getReg .x28 = p.serial n
  val : NodeRegs s .x13 .x14 .x15 x
def free := [Reg.x3,.x6,.x7,.x13,.x14,.x15,.x28]
theorem Frame.keep {s t : MachineState} {p : Info} (f : Frame p s) (g : RegsPreserved free s t) : Frame p t :=
  ⟨(g _ (by decide)).trans f.1,(g _ (by decide)).trans f.2.1,
    (g _ (by decide)).trans f.2.2.1,(g _ (by decide)).trans f.2.2.2⟩

variable {p : Info} {s t : MachineState} {w : Bool} {n : Nat} {x : Node}
theorem SavedAt.transport {u : MachineState} {a : Nat} {z : Option Node} (f : SavedAt s t a z)
    (eq : u.mem = t.mem) : SavedAt s u a z := by
  cases z <;> simp only [SavedAt,AtNode,NodeAt,MachineState.getMem,eq] at * <;> exact f
theorem mark (h : Live p s w n x) (hp : s.pc = pc 193) (hn : n ≤ 35) :
    ∃ v j, Steps Sign.image s j j v ∧ j ≤ 10 ∧
      v.pc = (if n = 0 then pc 203 else pc 168) ∧ Live p v w n x ∧
      RegsPreserved free s v ∧ Changes s v p.slot (choose x (p.serial n) p.want) (choose x (p.serial n) p.guard) := by
  obtain ⟨a,k,e,ek,q,ra,ma⟩ := sibling hp h.f.2.2.1 p.good.ok h.val
  obtain ⟨b,l,f,fl,r,rb,mb⟩ := guardStore q (x:=x)
    ⟨(ra _ (by decide)).trans h.val.1,(ra _ (by decide)).trans h.val.2.1,(ra _ (by decide)).trans h.val.2.2⟩
  have g := run 202 1 loopCond (by decide) b r trivial
  let v := loopCond.res.toState b
  have rc : RegsPreserved [.x6] s v := by
    have c : RegsPreserved [.x6] b v := SymState.regsPreserved rfl b _
    exact fun z hz => (c z hz).trans ((rb z hz).trans (ra z (by simp)))
  have rd : RegsPreserved free s v := fun z hz => rc _ (by simp only [free,List.mem_cons,List.not_mem_nil,or_false] at *;tauto)
  rw [h.id,h.f.2.1] at ma
  rw [ra .x28 (by decide),ra .x31 (by decide),h.id,h.f.2.2.2] at mb
  have m := writeChanges p.good ma mb
  have safe (z : Word) (hz : z.toNat < 8192) : v.getMem z = s.getMem z := by
    have l := p.good.1
    change b.getMem z = _
    rw [mb.2 z (fun _ => .inl hz),ma.2 z (fun _ => .inl (by omega))]
  refine ⟨_,_,(e.trans f).trans g,by change k+l+1 ≤ 10;omega,?_,?_,rd,
    ⟨m.m,?_,?_⟩⟩
  · change (if (v.getReg .x4).ult (v.getReg .x28) then pc 168 else pc 203) = _
    rw [rc _ (by decide),rc _ (by decide),h.id,h.f.1]
    have := p.bound
    simp only [BitVec.ult,BitVec.toNat_ofNat,Info.serial,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  · obtain ⟨op,src,len,dst,u,y⟩ := h.port
    exact ⟨h.f.keep rd,⟨(rc _ (by decide)).trans op,(rc _ (by decide)).trans src,(rc _ (by decide)).trans len,
      (rc _ (by decide)).trans dst,(safe _ (by decide)).trans u,(safe _ (by decide)).trans y⟩,
      (rc _ (by decide)).trans h.r,(rc _ (by decide)).trans h.id,
      (rc _ (by decide)).trans h.val.1,(rc _ (by decide)).trans h.val.2.1,(rc _ (by decide)).trans h.val.2.2⟩
  · exact m.xok.transport rfl
  · exact m.yok.transport rfl
#print axioms mark
end Alias29.Images.Ring
