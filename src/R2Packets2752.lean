import SignLogOwnerAtom2752

/-! See R2Packets2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows.Orders (Label)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Endpoint Atom position widen)
open Alias29.U2752.MaskClasses (joinWords joinPacket join_match)
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word mkQuery)

theorem ring_pair_inj (p : Place) (r : Fin 2) (i : Fin 256) (d : Fin 8) (n : Fin 5) :
    Function.Injective (fun v : Endpoint × Endpoint => Atom.query p (.ring r i d n v.1 v.2)) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ e
  have eq : Atom.ring r i d n x y = Atom.ring r i d n a b := Atom.query_inj p e
  cases eq
  rfl

theorem tip_pair_inj (p : Place) (i : Fin 64) :
    Function.Injective (fun v : Endpoint × Endpoint => Atom.query p (.tip i v.1 v.2)) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ e
  have eq : Atom.tip i x y = Atom.tip i a b := Atom.query_inj p e
  cases eq
  rfl

theorem join_matches_atom (p : Place) (h : Fin 5) (i : Fin 32) (x y : Label) :
    joinPacket h.val i.val (position p).val x.val y.val = Atom.query p (.merge h i x y) := by
  exact congrArg (fun n : ℕ => (⟨0,BitVec.ofNat 512 n⟩ : Query))
    (join_match (position p) h i (widen x) (widen y) x.isLt y.isLt)

theorem join_pair_inj (h i p : ℕ) :
    Function.Injective (fun v : Label × Label => joinPacket h i p v.1.val v.2.val) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ e
  have read (j : ℕ) (lt : j < 8) :
      joinWords h i p x.val y.val j = joinWords h i p a.val b.val j := by
    have w := congrArg (fun q : Query => unpackWord q.2 j) e
    change unpackWord (joinPacket h i p x.val y.val).2 j =
      unpackWord (joinPacket h i p a.val b.val).2 j at w
    unfold joinPacket at w
    rw [query_word 1 (by decide) _ lt,query_word 1 (by decide) _ lt] at w
    exact w
  have lo := congrArg BitVec.toNat (read 2 (by decide))
  have hi := congrArg BitVec.toNat (read 3 (by decide))
  have lo' := congrArg BitVec.toNat (read 4 (by decide))
  have hi' := congrArg BitVec.toNat (read 5 (by decide))
  simp only [joinWords,BitVec.toNat_ofNat,Nat.mod_mod] at lo hi lo' hi'
  have small (v : Label) : v.val / 2^64 < 2^64 := Nat.div_lt_of_lt_mul v.isLt
  rw [Nat.mod_eq_of_lt (small x),Nat.mod_eq_of_lt (small a)] at hi
  rw [Nat.mod_eq_of_lt (small y),Nat.mod_eq_of_lt (small b)] at hi'
  have left : x = a := Fin.ext (by omega)
  have right : y = b := Fin.ext (by omega)
  exact Prod.ext left right

theorem join_high_bit : joinPacket 0 0 0 0 0 = joinPacket 0 0 0 (2^128) 0 := by
  apply congrArg (mkQuery 1 (by decide))
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl

#print axioms ring_pair_inj
#print axioms tip_pair_inj
#print axioms join_matches_atom
#print axioms join_pair_inj
#print axioms join_high_bit
end Uniform2752.Reuse.Mask.LogRows
end
