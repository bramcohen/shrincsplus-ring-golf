import SignPathSelected

/-! Compute the sibling for each of the 36 path slots directly from
the four earlier traversal inputs and the current offer state. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value)
open Lower (Pairs)
open PathWire (profile owner ownerRow observed slot start count ownerStart
  topCount topNode lowerNode ownerNode)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

variable {p : Place} {s old d : MachineState} {r : Nat} {ps : Pairs}
  {a : BitVec 256} {i : Fin 36} {x : Word × Word}

namespace OwnerCodec.Earlier

/-- The traversal fills slots in descending wire order. The boundaries
below include the profile-specific HT3 and HT1 lengths. -/
def siblingAt (e : Earlier p s) (r : Nat) (ps : Pairs) (i : Fin 36) :=
  let n := 35-i.val
  if n < topCount (key p) then topNode p e.topIn n
  else if n < start (key p) .ht1 then
    lowerNode p .ht2 (e.pairs .ht2) (e.lowerIn .ht2) (n-start (key p) .ht2)
  else if n < start (key p) .ht0 then
    lowerNode p .ht1 (e.pairs .ht1) (e.lowerIn .ht1) (n-start (key p) .ht1)
  else if n < ownerStart (key p) then
    lowerNode p .ht0 (e.pairs .ht0) (e.lowerIn .ht0) (n-start (key p) .ht0)
  else ownerNode (key p) r ps s (n-ownerStart (key p))

private theorem reverse_slot {n : Nat} (hn : n < 36) : 35-(slot n).val = n := by
  simp only [slot]
  omega

theorem source_eq {e : Earlier p s} (src : e.Source r ps i x) :
    e.siblingAt r ps i = x := by
  have last := PathWire.total (key p)
  unfold OwnerPath.height at last
  have a2 : start (key p) .ht2 = topCount (key p) := rfl
  have a1 : start (key p) .ht1 = start (key p) .ht2 + count (key p) .ht2 := rfl
  have a0 : start (key p) .ht0 = start (key p) .ht1 + count (key p) .ht1 := rfl
  have bottom : ownerStart (key p) = start (key p) .ht0 + count (key p) .ht0 := rfl
  rcases src with ⟨q,hq,rfl,rfl⟩|⟨l,q,hq,rfl,rfl⟩|⟨q,hq,rfl,rfl⟩
  · simp only [siblingAt,reverse_slot (show q < 36 by omega),if_pos hq]
  · have room := PathWire.room (key p) l
    simp only [siblingAt,reverse_slot (show start (key p) l + q < 36 by omega)]
    cases l
    · rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
    · rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
        Nat.add_sub_cancel_left]
  · simp only [siblingAt,reverse_slot (show ownerStart (key p) + q < 36 by omega)]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      Nat.add_sub_cancel_left]

theorem source_at (e : Earlier p s) (r : Nat) (ps : Pairs) (i : Fin 36) :
    e.Source r ps i (e.siblingAt r ps i) := by
  have witness : ∃ x, e.Source r ps i x := by
    rcases PathWire.cover (key p) i with ⟨q,hq,eq⟩|⟨l,q,hq,eq⟩|⟨q,hq,eq⟩
    · exact ⟨_,.inl ⟨q,hq,eq,rfl⟩⟩
    · exact ⟨_,.inr (.inl ⟨l,q,hq,eq,rfl⟩)⟩
    · exact ⟨_,.inr (.inr ⟨q,hq,eq,rfl⟩)⟩
  obtain ⟨x,hx⟩ := witness
  rwa [source_eq hx]

end OwnerCodec.Earlier

namespace Attached.Route.Records

local notation "picked" => ownerRow a (profile p)
local notation "pairs" => observed (profile p) picked s

def siblingValue (f : Records p a old d s) (i : Fin 36) : Nat :=
  let x := f.prior.earlier.siblingAt picked pairs i
  value x.1 x.2

def Bounded (f : Records p a old d s) := ∀ i, f.siblingValue i < 131 * 2^120

theorem bounded_iff (f : Records p a old d s) :
    f.Bounded ↔ ∀ i x, f.prior.earlier.Source picked pairs i x →
      value x.1 x.2 < 131 * 2^120 := by
  constructor
  · intro small i x src
    rw [← OwnerCodec.Earlier.source_eq src]
    exact small i
  · intro bound i
    exact bound i _ (f.prior.earlier.source_at picked pairs i)

/-- All path components are determined before the offer is issued. -/
def pathFields (f : Records p a old d s) (small : f.Bounded) : OwnerCodec.Path (profile p) :=
  fun i => Wire.pathField (profile p) i (f.siblingValue i) (small i)

theorem path_eq {f : Records p a old d s} (small : f.Bounded) {ys : OwnerCodec.Path (profile p)}
    (src : f.Sources picked pairs ys) : ys = f.pathFields small := by
  funext i
  obtain ⟨x,hx,_,eq⟩ := src i
  have same : f.siblingValue i = value x.1 x.2 := by
    simp only [siblingValue,OwnerCodec.Earlier.source_eq hx]
  apply Fin.ext
  rw [eq]
  change Verifier.pathQuotient _ (value x.1 x.2) =
    Verifier.pathQuotient _ (f.siblingValue i)
  rw [same]

end Attached.Route.Records
end Alias29.U2752.Signer.Scan
