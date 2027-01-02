import SignOwnerInnerRows
import HT3Matched2752

/-! The first matched insertion uses the shared parent's empty list
and its own parent's modulus. All fields are determined by the
installed rows, with arbitrary initial frame memory. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open TopSeek (word)
open Uniform2752.JoinLabel (divisor)
variable {s t u : MachineState} {h : Height}

def Height.parentRecord : Height → Word
  | .four => 0x2fae90 | .five => 0x3a1450 | .six => 0x3ced50

def Height.grand : Height → Word
  | .four => 0x101100 | .five => 0x101200 | .six => 0x101400

def Height.modulus : Height → Nat
  | .four => 512 | .five => 16 | .six => 16

structure ParentData (h : Height) (s : MachineState) : Prop where
  start : word s h.parentPtr 0 = h.parentRecord
  finish : word s h.parentPtr 4 = h.parentRecord
  parent : word s h.parentPtr 20 = h.grand
  header : s.getMem (h.parentPtr+32) = 0x600
  modulus : word s h.grand 12 = divisor h.modulus

private theorem data {i j m d : Nat} {a b : Word}
    (face : Face i false a b 0 s) (p : Inner i 256 1 s) (g : Inner j m d s)
    (node : h.parentPtr = framePtr i) (list : extend a = h.parentRecord)
    (parent : h.grand = framePtr j) (link : extend (parentPtr i) = h.grand)
    (modulus : extend (atByte m) = divisor h.modulus) :
    ParentData h s := by
  constructor
  · rw [node]; exact (congrArg (BitVec.zeroExtend 64) face.start).trans list
  · rw [node]; exact (congrArg (BitVec.zeroExtend 64) face.finish).trans list
  · rw [node]; exact (congrArg (BitVec.zeroExtend 64) p.link).trans link
  · rw [node]; exact p.header rfl
  · rw [parent]; exact (congrArg (BitVec.zeroExtend 64) g.modulus).trans modulus

theorem Installed.parentData (e : Installed h s) : ParentData h s := by
  have rows := e.firsts.2
  have all := e.headers
  cases h <;> simp only [capacity,List.cons_append,List.nil_append,Firsts,moduli,Headers]
    at rows all
  · exact data rows.2.2.2.1 (all.2.2.2.1 (by decide)) (all.2.2.1 (by decide)) rfl rfl rfl rfl rfl
  · exact data rows.2.2.2.2.1 (all.2.2.2.2.1 (by decide)) (all.2.2.2.1 (by decide)) rfl rfl rfl rfl rfl
  · exact data rows.2.2.2.2.2.1 (all.2.2.2.2.2.1 (by decide)) (all.2.2.2.2.1 (by decide))
      rfl rfl rfl rfl rfl

def Ancestor (h : Height) (x : Word) :=
  0x101000 ≤ x.toNat ∧ x.toNat < h.firstFrame ∧ x ≠ h.parentPtr+24

theorem ParentData.keep (a : ParentData h s)
    (mem : ∀ x, Ancestor h x → t.getMem x = s.getMem x) : ParentData h t := by
  constructor
  · rw [word,mem _ (by cases h <;> unfold Ancestor <;> decide)]; exact a.start
  · rw [word,mem _ (by cases h <;> unfold Ancestor <;> decide)]; exact a.finish
  · rw [word,mem _ (by cases h <;> unfold Ancestor <;> decide)]; exact a.parent
  · rw [mem _ (by cases h <;> unfold Ancestor <;> decide)]; exact a.header
  · rw [word,mem _ (by cases h <;> unfold Ancestor <;> decide)]; exact a.modulus

theorem ParentData.menu {q : Hash} {p : Word} {f b : Nat} (a : ParentData h s)
    (e : OwnerMenu.Entry s p f b 0) (out : OwnerMenu.Result q s u t p f b 0)
    (after : h.firstFrame ≤ f) : ParentData h t := by
  apply a.keep
  rintro x ⟨lo,hi,_⟩
  have := e.apart
  exact out.frame x (e.outside x (by omega)) (by omega) (.inl (by omega))
    (fun i eq => by cases eq)

theorem ParentData.slot (a : ParentData h s) (ptr : s.getReg .x4 = h.parentPtr) :
    TopHash.slot s = h.parentRecord := by
  rw [TopHash.slot,ptr]
  have x := a.finish
  rw [word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero] at x
  exact x

theorem ParentData.table (a : ParentData h s) (ptr : s.getReg .x4 = h.parentPtr) :
    HT3.Matched.Table s 0 h.modulus := by
  have parent : TopHash.parent s = h.grand := by rw [TopHash.parent,ptr]; exact a.parent
  have start : TopHash.start s = h.parentRecord := by
    rw [TopHash.start,ptr]
    have x := a.start
    rw [word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero] at x
    exact x
  have slot := a.slot ptr
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [ptr]; cases h <;> constructor <;> decide
  · rw [parent]; cases h <;> constructor <;> decide
  · rw [slot]; cases h <;> constructor <;> decide
  · rw [ptr,slot]; cases h <;> decide
  · rw [parent,slot]; cases h <;> decide
  · rw [ptr,start]; cases h <;> decide
  · rw [start]; cases h <;> decide
  · rw [start,slot,Nat.mul_zero,Nat.add_zero]
  · cases h <;> unfold Uniform2752.JoinLabel.Fits <;> decide
  · rw [TopHash.modulus,parent]; exact a.modulus

end Alias29.U2752.Signer.Scan.Stores.Owner
