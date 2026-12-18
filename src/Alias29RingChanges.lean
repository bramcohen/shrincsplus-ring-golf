import Alias29RingCapture
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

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
end Alias29.Images.Ring
