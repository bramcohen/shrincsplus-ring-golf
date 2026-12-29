import HT3KeygenGroup
import HT3CoeffGroups

/-! Every exported keygen triple survives the remaining groups and
the setup of the first packet after the leaf loop. -/

namespace Alias29.U2752.Keygen.HT3Triple
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree
open LeafMark
open Signer
open Signer.HT3Coeff (Earlier earlier_triple number idealLeaf)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

variable {s t : MachineState} {g k f : Nat} {h : Hash} {seed : BitVec 128}

open LeafAll (Groups Returned AtPorts)
variable {ra sp : Word}

private theorem earlier (path : Groups .keygen h seed g s t) : Earlier s t (12*g) := by
  intro p lo hi
  apply path.frame
  unfold LeafAll.OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
    LeafAll.OutsideLoop Outside
  exact ⟨⟨by omega,by omega⟩,⟨⟨by omega,by simp⟩,by omega⟩,by omega,.inl hi⟩

theorem groups (path : Groups .keygen h seed g s t) (lo : g ≤ k) (hk : k < 35) :
    Outputs h t k 0 (number h seed k) := by
  induction path with
  | last q =>
    have : k = 34 := by omega
    subst k
    exact from_part q
  | @next g s u v t hg q rest ih =>
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · subst k
      intro j _ hj
      refine earlier_triple (from_part q j (Nat.zero_le _) hj) (earlier rest) ?_ (by omega)
      unfold LeafMark.size at hj
      omega
    · exact ih lt

theorem returned (q : Returned .keygen h seed s t) (hf : f < 412) :
    HT3Marks.Triple t f (Top.triple (idealLeaf h seed f)) := by
  obtain ⟨_,_,path⟩ := q.trace
  have out := groups path (k := f/12) (Nat.zero_le _) (by omega) (f%12) (Nat.zero_le _)
    (by unfold LeafMark.size; omega)
  unfold HT3Marks.value at out
  rw [show 12*(f/12)+f%12 = f by omega] at out
  exact out

theorem at_ports (q : AtPorts .keygen h seed ra sp t) (hf : f < 412) :
    HT3Marks.Triple t f (Top.triple (idealLeaf h seed f)) := by
  obtain ⟨_,_,done,p⟩ := q.trace
  exact earlier_triple (returned done hf) (HT3Coeff.Kept.ports p).triples hf le_rfl

#print axioms groups
#print axioms returned
#print axioms at_ports
end Alias29.U2752.Keygen.HT3Triple
