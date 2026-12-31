import Alias29TreeData
import Alias29TreeStack
import Alias29TreeLeafPos
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 3400
set_option maxHeartbeats 115000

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
end Alias29.Images.Tree
