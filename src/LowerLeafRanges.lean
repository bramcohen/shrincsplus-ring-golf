import LowerLeafGroupSpec
import LowerLeafDispatch

/-! The builder writes scratch, triples in increasing order, and the
mark buffer for the selected leaf. Later groups cannot overwrite an
earlier triple or revisit the earlier leaf selected by the caller. -/

namespace Alias29.U2752.LowerLeaf.All
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1100000

variable {l : Layer} {h : Hash} {s t u : MachineState} {tree : Word} {g : Nat}

def Protected (p : Word) : Prop :=
  p.toNat < 0x2000 ∨ (0x6210 ≤ p.toNat ∧ p.toNat < 0x80000) ∨
  (0x92000 ≤ p.toNat ∧ p.toNat < 0x800000) ∨ 0x830000 ≤ p.toNat

def Fixed (s t : MachineState) := ∀ a, Protected a → t.getMem a = s.getMem a

theorem Fixed.trans (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  fun p hp => (b p hp).trans (a p hp)

theorem Fixed.chosen (a : Fixed s t) (l : Layer) :
    t.getMem (chosen l) = s.getMem (chosen l) :=
  a _ (.inl (by cases l <;> decide))

def Buffer (l : Layer) (s t : MachineState) :=
  ∀ p : Word, bufferBase l ≤ p.toNat → p.toNat < bufferBase l + 24*1134 →
    t.getMem p = s.getMem p

/-- Reading a group after all its successors. The buffer conclusion
is used when the group contains the selected leaf. -/
structure Stored (l : Layer) (g : Nat) (s t : MachineState) : Prop where
  values : ∀ p : Word, 0x80000 + 72*(12*g) ≤ p.toNat →
    p.toNat < 0x80000 + 72*(12*g + size l g) → t.getMem p = s.getMem p
  marks : (s.getMem (chosen l)).toNat < 12*g + size l g → Buffer l s t

theorem triple_addr {f j : Nat} (hf : f < 992) (hj : j < 9) :
    (LeafMark.triples f + BitVec.ofNat 64 (8*j)).toNat = 0x80000 + 72*f + 8*j := by
  rw [BitVec.toNat_add,triples_nat hf.le,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8*j < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

theorem Stored.word (w : Stored l g s t) {i j : Nat} (hi : i < size l g) (hj : j < 9) :
    let a := LeafMark.triples (12*g+i) + BitVec.ofNat 64 (8*j)
    t.getMem a = s.getMem a := by
  have hf : 12*g+i < 992 := by cases l <;> simp only [size,count] at hi <;> omega
  apply w.values <;> rw [triple_addr hf hj] <;> omega

/-- A suffix starting with group g protects the earlier groups. -/
structure Prior (l : Layer) (g : Nat) (s t : MachineState) : Prop where
  fixed : Fixed s t
  earlier : ∀ p : Word, 0x80000 ≤ p.toNat → p.toNat < 0x80000 + 72*(12*g) →
    t.getMem p = s.getMem p
  marks : (s.getMem (chosen l)).toNat < 12*g → Buffer l s t

theorem Prior.group (q : GroupFrame l s t g tree) (hg : g < groups l) : Prior l g s t := by
  have := number hg
  have bound : 0x800000 ≤ bufferBase l ∧ bufferBase l + 24*1134 ≤ 0x830000 := by
    cases l <;> decide
  constructor
  · intro p hp
    unfold Protected at hp
    apply q.frame <;> omega
  · intro p lo hi
    apply q.frame <;> omega
  · exact fun h => q.buffer (.inl h)

theorem Prior.trans (a : Prior l g s t) (b : Prior l (g+1) t u) : Prior l g s u := by
  refine ⟨a.fixed.trans b.fixed,fun p lo hi => ?_,fun h p lo hi => ?_⟩
  · exact (b.earlier _ lo (by omega)).trans (a.earlier _ lo hi)
  · exact (b.marks (by rw [a.fixed.chosen l]; omega) _ lo hi).trans (a.marks h _ lo hi)

theorem Prior.stored (a : Prior l (g+1) s t) : Stored l g s t := by
  have : size l g ≤ 12 := Nat.min_le_left _ _
  exact ⟨fun p lo hi => a.earlier p (by omega) (by omega),fun h => a.marks (by omega)⟩

def Segment (h : Hash) (s t : MachineState) : Prop := ∃ k c b, Exact h s t k c b

theorem Segment.refl (h : Hash) (s : MachineState) : Segment h s s :=
  ⟨0,0,0,.steps (Steps.refl _)⟩

theorem Segment.trans (a : Segment h s t) (b : Segment h t u) : Segment h s u := by
  obtain ⟨_,_,_,r⟩ := a
  obtain ⟨_,_,_,q⟩ := b
  exact ⟨_,_,_,r.trans q⟩

end Alias29.U2752.LowerLeaf.All
