import SignMenuRouteComparison
import SignOwnerRecordFirst
import SignOwnerLastSibling

/-! Statement and proofs; built by the lead before landing.

At the common endpoint of the second owner visit, the two records written by the first two menu
calls are complete: each holds the two root words of its menu reply and the label of its tag. The
left record was written before the second visit and its words are kept by the return, the right
record is written by the second visit itself. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Stores
set_option autoImplicit false

variable {A : Word → Prop} {old decoded s v t : MachineState} {p : Place} {n b : Nat} {q : Hash}

private theorem recordTags {h : Owner.Height} {x y l r w : MachineState}
    (left : OwnerMenu.Result q x l w h.tip h.firstFrame h.firstList 0)
    (right : OwnerMenu.Result q y r t h.tip h.secondFrame h.secondList 0)
    (back : Owner.RightReturn h w t) :
    TopSeek.label t h.leftRecord = tag q x l h.firstFrame h.firstList ∧
    TopSeek.label t h.rightRecord = tag q y r h.secondFrame h.secondList := by
  have keep : TopSeek.label t h.leftRecord = TopSeek.label w h.leftRecord := by
    rw [TopSeek.label,TopSeek.word,back.left _ (by cases h <;> decide) (by cases h <;> decide)]
    rfl
  rw [keep]
  constructor
  · apply BitVec.eq_of_toNat_eq
    exact (Owner.word_read h.leftRecordSpan.1 w 24).trans left.label
  · apply BitVec.eq_of_toNat_eq
    exact (Owner.word_read h.rightRecordSpan.1 t 24).trans right.label

theorem Second.menu_records (c : Second A old decoded p n b q s v t) :
    ∃ x l w y r,
      OwnerMenu.Result q x l w (Route.height p).tip (Route.height p).firstFrame
        (Route.height p).firstList 0 ∧
      OwnerMenu.Result q y r t (Route.height p).tip (Route.height p).secondFrame
        (Route.height p).secondList 0 ∧
      MenuRecord t (Route.height p).leftRecord
        (OwnerMenu.reply q x l (Route.height p).firstFrame (Route.height p).firstList 0) ∧
      MenuRecord t (Route.height p).rightRecord
        (OwnerMenu.reply q y r (Route.height p).secondFrame (Route.height p).secondList 0) := by
  obtain ⟨z,y,k,first,_,_,right,back⟩ := c.trace
  obtain ⟨x,l,_,_,_,left⟩ := first.trace
  obtain ⟨ta,tb⟩ := recordTags left right back
  refine ⟨x,l,z,y,k,left,right,⟨?_,?_,ta⟩,⟨right.root.first,right.root.second,tb⟩⟩
  · exact (back.left _ (by cases Route.height p <;> decide)
      (by cases Route.height p <;> decide)).trans left.root.first
  · exact (back.left _ (by cases Route.height p <;> decide)
      (by cases Route.height p <;> decide)).trans left.root.second

#print axioms Second.menu_records
end Alias29.U2752.Signer.Scan.Attached.Route
