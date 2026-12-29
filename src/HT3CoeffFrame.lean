import HT3CoeffTable

/-! Preserve both the retained marks and the exported triple for
any earlier leaf, without requiring agreement on later slots. -/

namespace Alias29.U2752.Signer.HT3Coeff
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
open LeafAll (digits limbs prologue)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {f k n g j X : Nat} {h : Hash} {lf : Top.Leaf}

structure Output (s : MachineState) (f : Nat) (lf : Top.Leaf) : Prop where
  bank : HT3Disclose.Loaded s f lf
  triple : HT3Marks.Triple s f (Top.triple lf)

structure Kept (s t : MachineState) (k : Nat) : Prop where
  marks : ∀ i < 945*k, Retained.read t i = Retained.read s i
  triples : ∀ p : Word, 0x80000 ≤ p.toNat → p.toNat < 0x80000 + 72*k →
    t.getMem p = s.getMem p

theorem Kept.trans (a : Kept s u k) (b : Kept u t n) (le : k ≤ n) : Kept s t k :=
  ⟨fun i hi => (b.marks i (by omega)).trans (a.marks i hi),
    fun p lo hi => (b.triples p lo (by omega)).trans (a.triples p lo hi)⟩

theorem Kept.leaf (q : HT3Marks.Built h s t g j X) : Kept s t (12*g+j) := by
  refine ⟨q.retained.keep,?_⟩
  intro p lo hi
  have bound : 12*g+j < 412 := by
    have := q.retained.bound
    omega
  exact q.actual.frame p ⟨⟨⟨.inr (.inl (by omega)),fun _ =>
    ⟨.inl (by omega),.inl (by omega)⟩⟩,.inr (by omega)⟩,.inl hi⟩

/-- All slots in the exported prefix, independent of the signer's mark banks. -/
def Earlier (s t : MachineState) (k : Nat) :=
  ∀ p : Word, 0x80000 ≤ p.toNat → p.toNat < 0x80000 + 72*k → t.getMem p = s.getMem p

private theorem node {p : Word} {x : Node} (a : NodeAt s p x) (keep : Earlier s t k)
    (bound : k ≤ 412) (lo : 0x80000 ≤ p.toNat) (hi : p.toNat + 16 < 0x80000 + 72*k) :
    NodeAt t p x := by
  unfold Earlier at keep
  rw [NodeAt,keep p lo (by omega),keep,keep]
  · exact a
  all_goals
    rw [BitVec.toNat_add]
    first | rw [show (8#64).toNat = 8 from rfl] | rw [show (16#64).toNat = 16 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem earlier_triple {xs : Node × Node × Node} (a : HT3Marks.Triple s f xs)
    (kept : Earlier s t k) (lt : f < k) (bound : k ≤ 412) : HT3Marks.Triple t f xs := by
  have ptr := triples_nat (show f < 412 by omega)
  refine ⟨node a.1 kept bound (by omega) (by omega),
    node a.2.1 kept bound ?_ ?_,node a.2.2 kept bound ?_ ?_⟩
  all_goals
    rw [BitVec.toNat_add]
    first | rw [show (24 : Word).toNat = 24 from rfl]
          | rw [show (48 : Word).toNat = 48 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem Output.keep (a : Output s f lf) (kept : Kept s t k) (lt : f < k)
    (bound : k ≤ 412) : Output t f lf := by
  refine ⟨?_,?_⟩
  · intro d hd i hi
    have limit : i < 43 := by unfold Top.width at hi; split at hi <;> omega
    rw [HT3Disclose.stored_iff,kept.marks _ (by unfold LeafMark.index; omega)]
    exact HT3Disclose.stored_iff.mp (a.bank d hd i hi)
  · exact earlier_triple a.triple kept.triples lt bound

#print axioms earlier_triple
#print axioms Kept.leaf
#print axioms Output.keep
end Alias29.U2752.Signer.HT3Coeff
