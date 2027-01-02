import SignHT0Owner
import SignPathRoute

/-! Effects of the owner offer on the path buffer, decoder words and
sibling labels. These facts apply on every return from the callback. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Stores.OwnerOffer (Tree Outside Pair regs)
open Stores.OwnerOffer.Callback (Done Away)
open Lower (Pairs)
open OwnerPath (sibling)
open PathWire (Span profile owner ownerNode)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1600000

variable {s t d old : MachineState} {p : Place} {a b : BitVec 256}
  {h : Tree} {ps : Pairs} {r : Nat} {k : Fin 4}

namespace Stores.OwnerOffer.Callback

/-- The screen's digit buffer ends below the path area, and the
saved registers are above it. -/
theorem Done.path_span (done : Done h s t b) : Span s t := by
  intro x lo hi
  exact done.frame x ⟨.inl (by omega),.inr (by omega),.inr (by omega),
    by rintro rfl; exact absurd lo (by decide)⟩
    (by rintro rfl; exact absurd lo (by decide))

theorem Done.path_header (done : Done h s t b) (x : Word)
    (hx : x ∈ [0x1900,0x1908,4376,4368]) : t.getMem x = s.getMem x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> apply done.frame <;>
    first | decide | unfold Away Outside; decide

theorem Done.path_table (done : Done h s t b) (table : PathData.Table s) : PathData.Table t := by
  refine table.transfer ?_
  intro x lo _
  exact done.frame x ⟨.inr (by omega),.inr (by omega),.inr (by omega),
    by rintro rfl; exact absurd lo (by decide)⟩
    (by rintro rfl; exact absurd lo (by decide))

private theorem kept_word (done : Done h s t b) (x : Word)
    (lo : 0x80000 ≤ x.toNat) (hx : Outside x) : t.getMem x = s.getMem x :=
  done.frame x ⟨hx,.inr (by omega),.inr (by omega),
    by rintro rfl; exact absurd lo (by decide)⟩
    (by rintro rfl; exact absurd lo (by decide))

theorem Done.path_label (done : Done h s t b) (x : Word) (cell : Lower.Cell x)
    (apart : x.toNat + 16 ≤ 0x100010 ∨ 0x100070 ≤ x.toNat) :
    PathWire.words t x = PathWire.words s x := by
  obtain ⟨lo,hi,_⟩ := cell
  have high : (x+8).toNat = x.toNat + 8 := by
    rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
  exact Prod.ext (kept_word done x lo (by unfold Outside; omega))
    (kept_word done (x+8) (by omega) (by unfold Outside; omega))

end Stores.OwnerOffer.Callback

namespace Attached.Route

def Records.callback (f : Records p a old d s) (done : Done h s t b) :
    Records p a old d t :=
  f.move done.path_span done.path_header

end Attached.Route

namespace PathWire

/-- Only the label words of the owner siblings need to be outside
the count word and saved registers. -/
def Separated (k : Fin 4) (r : Nat) (ps : Pairs) :=
  ∀ j, j ≤ OwnerPath.top (owner k) →
    (sibling r j ps).toNat + 16 ≤ 0x100010 ∨ 0x100070 ≤ (sibling r j ps).toNat

/-- The current offer supplies the separation of both root entries.
The interior sibling labels may lie on either side of the save area. -/
theorem Separated.of_pair (pair : Pair (regs s))
    (left : s.getReg .x17 = (ps (OwnerPath.top (owner k))).1)
    (right : s.getReg .x18 = (ps (OwnerPath.top (owner k))).2)
    (below : ∀ j, j < OwnerPath.top (owner k) →
      (sibling r j ps).toNat + 16 ≤ 0x100010 ∨ 0x100070 ≤ (sibling r j ps).toNat) :
    Separated k r ps := by
  intro j hj
  rcases lt_or_eq_of_le hj with lt|eq
  · exact below j lt
  right
  subst j
  rw [sibling,← left,← right]
  have l : 0x104000 ≤ (s.getReg .x17).toNat := pair.1.1
  have u : 0x104000 ≤ (s.getReg .x18).toNat := pair.2.1
  split <;> omega

theorem ownerNode_callback (done : Done h s t b)
    (trail : OwnerPath.Trail (owner k) r ps t) (sep : Separated k r ps) (q : Nat) :
    ownerNode k r ps t q = ownerNode k r ps s q :=
  done.path_label _ (trail.other _ (Nat.sub_le _ _)) (sep _ (Nat.sub_le _ _))

end PathWire
end Alias29.U2752.Signer.Scan
