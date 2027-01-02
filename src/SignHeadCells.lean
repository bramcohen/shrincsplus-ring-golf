import SignHeadStages

/-! Word-level frames for the final nonce and carry rows. A lower
call can write its own nonce and two carry limbs at handoff. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open PathWire (Span Prior SamePads profile owner ownerStart ownerRow)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old d s t u entry : MachineState} {p : Place}
  {n b rest : Nat} {q : Hash} {a : BitVec 256} {mark : Mark} {l : Layer}
  {P : Projection} {st : St} {budget : Layer → Nat} {post : MachineState → Prop}

namespace HeadTrail

variable {pr : Prior p d s} {x : Word}

/-- The second group consists of the five nonce triples, opposite
node and four carry triples. It ends before the first path record. -/
abbrev Slot (x : Word) :=
  x = 0x70010 ∨ (0x70c90 ≤ x.toNat ∧ x.toNat < 0x70d80)

private theorem inside (hx : Slot x) : HeadWord x := by
  unfold HeadWord
  rcases hx with rfl|h
  · decide
  · omega

abbrev Miss (l : Layer) (x : Word) := x ∉ [Lower.carrySlot (lower l),
  Lower.carrySlot (lower l)+8, Lower.nonceSlot (lower l)]

private theorem away {stage : PathWire.Stage p (lower l) s t} (h : Handed l stage)
    (hx : Slot x) (clear : Miss l x) : t.getMem x = s.getMem x := by
  refine (h.after.frame x ?_).trans (h.before x (inside hx))
  have mid : 0x70010 ≤ x.toNat ∧ x.toNat < 0x70d80 := by
    rcases hx with rfl|h
    · decide
    · omega
  have ne (y : Word) (hy : y.toNat < 0x70010) : x ≠ y := by rintro rfl; omega
  refine ⟨⟨.inl (by omega),?_⟩,ne _ (by decide),?_⟩
  · unfold Miss at clear
    simp only [List.mem_cons,List.not_mem_nil,or_false] at clear ⊢
    exact fun h => h.elim (fun e => clear (.inl e)) (fun h =>
      h.elim (fun e => clear (.inr (.inl e))) (fun h =>
        h.elim (ne _ (by decide)) (fun h =>
          h.elim (fun e => clear (.inr (.inr e))) (ne _ (by decide)))))
  · have bound : 0x70480 ≤ markBase l ∧ markBase l + 24*count l ≤ 0x70c90 := by
      cases l <;> decide
    rcases hx with rfl|h
    · exact .inl (lt_of_lt_of_le (by decide) bound.1)
    · exact .inr (bound.2.trans h.1)

theorem after0 (w : HeadTrail pr) (hx : Slot x) :
    s.getMem x = pr.ring.getMem x := w.tail x (inside hx)

theorem after1 (w : HeadTrail pr) (hx : Slot x) (m : Miss .ht0 x) :
    s.getMem x = pr.call0.getMem x :=
  (w.after0 hx).trans (away w.zero hx m)

theorem after2 (w : HeadTrail pr) (hx : Slot x) (m : Miss .ht0 x) (n : Miss .ht1 x) :
    s.getMem x = pr.call1.getMem x :=
  (w.after1 hx m).trans (away w.one hx n)

theorem after3 (w : HeadTrail pr) (hx : Slot x) (m : Miss .ht0 x)
    (n : Miss .ht1 x) (r : Miss .ht2 x) :
    s.getMem x = pr.call2.getMem x :=
  (w.after2 hx m n).trans (away w.two hx r)

/-- The high salt word, two unused words per nonce and one per
opposite node or carry. The addresses are word starts. -/
def pads : List Word :=
  [0x70010, 0x70c98,0x70ca0, 0x70cb0,0x70cb8, 0x70cc8,0x70cd0,
   0x70ce0,0x70ce8, 0x70cf8,0x70d00, 0x70d18, 0x70d30, 0x70d48, 0x70d60, 0x70d78]

def Blank (s : MachineState) := ∀ x ∈ pads, s.getMem x = 0

theorem blank (w : HeadTrail pr) (z : Blank d) : Blank s := by
  intro x hx
  have ok : Slot x ∧ Miss .ht0 x ∧ Miss .ht1 x ∧ Miss .ht2 x ∧ HT3.Protected x := by
    simp only [pads,List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold HT3.Protected
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨i,j,k,m,h⟩ := ok
  exact (w.after3 i j k m).trans ((pr.top.frame _ h).trans (z x hx))

end HeadTrail
end Alias29.U2752.Signer.Scan.Attached.Route
