import Uniform2752MaskClasses
import SignLogOrders2752

/-! See R2PacketReads2752.md and R2Packets2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 600

open ShrincsGolf
open Alias29.U2752.MaskClasses (joinWords joinPacket)
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Uniform2752.GiveUp.LogRows.Orders (Label wire wire_injective)

private theorem mergeWord (h i p : Nat) (v : Label × Label) (k : Fin 4) :
    joinWords h i p v.1.val v.2.val (k.val + 2) = wire v k := by
  match k with
  | 0 =>
    apply BitVec.eq_of_toNat_eq
    change (v.1.val % 2^64) % 2^64 = v.1.val % 2^64
    exact Nat.mod_mod _ _
  | 1 => rfl
  | 2 =>
    apply BitVec.eq_of_toNat_eq
    change (v.2.val % 2^64) % 2^64 = v.2.val % 2^64
    exact Nat.mod_mod _ _
  | 3 => rfl

theorem readMerge (h i p : Nat) (v : Label × Label) (k : Fin 4) :
    unpackWord (joinPacket h i p v.1.val v.2.val).2 (k.val + 2) = wire v k :=
  (query_word 1 (by decide) (joinWords h i p v.1.val v.2.val)
    (j := k.val + 2) (by omega)).trans (mergeWord h i p v k)

attribute [local irreducible] joinPacket

theorem join_pair_inj (h i p : Nat) :
    Function.Injective (fun v : Label × Label => joinPacket h i p v.1.val v.2.val) := by
  intro v w eq
  apply wire_injective
  funext k
  exact (readMerge h i p v k).symm.trans
    ((congrArg (fun q : Query => unpackWord q.2 (k.val+2)) eq).trans (readMerge h i p w k))

#print axioms mergeWord
#print axioms readMerge
#print axioms join_pair_inj
end Uniform2752.Reuse.Mask.LogRows
end
