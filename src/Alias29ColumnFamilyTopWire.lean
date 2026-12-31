import Alias29JointDefinitions
import Alias29SrWire
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
set_option exponentiation.threshold 10000
structure Offer where
  l : Nat
  tree : Nat
  leaf : Nat
  a : FieldTree.Node
  b : FieldTree.Node
namespace Offer
def ok (x : Offer) := x.l < 16 ∧ x.tree < 2^64 ∧ x.leaf < 4096
def query (x : Offer) := wireHWots x.l x.tree x.leaf 0 x.a x.b
def tag (x : Offer) := 4+x.l*256+x.leaf*4096+x.a.toNat/2^128*2^48+x.b.toNat/2^128*2^49
theorem header {x : Offer} (h : x.ok) : (unpackWord x.query.2 0).toNat = x.tag := by
  have a := x.a.isLt
  have b := x.b.isLt
  unfold ok at h
  rw [query,wireHWots,query_word _ _ _ (by decide : 0 < 8*1)]
  simp only [ite_true,TAG_H_WOTS,hiBitNat,BitVec.toNat_ofNat,tag]
  omega
theorem low {x : Offer} (h : x.ok) : qLow x.query % 4096 = 4+x.l*256 := by
  rw [qLow,header h,tag]
  unfold ok at h
  omega
theorem inj {x y : Offer} (a : x.ok) (b : y.ok) (e : x.query = y.query) : x = y := by
  have u := (header a).symm.trans ((congrArg (fun q : Query => (unpackWord q.2 0).toNat) e).trans (header b))
  have ell := x.a.isLt
  have err := x.b.isLt
  have yell := y.a.isLt
  have yerr := y.b.isLt
  unfold tag at u
  unfold ok at a b
  have m (i : Nat) (hi : i < 8) := congrArg (fun q : Query => unpackWord q.2 i) e
  have tree := congrArg BitVec.toNat (m 1 (by decide))
  simp only [query,wireHWots,query_word _ _ _ (by decide : 1 < 8*1),if_neg (by decide : (1:Nat) ≠ 0),
    ite_true,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.2.1,Nat.mod_eq_of_lt b.2.1] at tree
  have ha : x.a = y.a := by
    apply Site.limbs (by omega)
    · have t := m 2 (by decide)
      simp only [query,wireHWots,query_word _ _ _ (by decide : 2 < 8*1)] at t
      exact t
    · have t := m 3 (by decide)
      simp only [query,wireHWots,query_word _ _ _ (by decide : 3 < 8*1)] at t
      exact t
  have hb : x.b = y.b := by
    apply Site.limbs (by omega)
    · have t := m 4 (by decide)
      simp only [query,wireHWots,query_word _ _ _ (by decide : 4 < 8*1)] at t
      exact t
    · have t := m 5 (by decide)
      simp only [query,wireHWots,query_word _ _ _ (by decide : 5 < 8*1)] at t
      exact t
  cases x;cases y
  simp only [Offer.mk.injEq]
  simp only at u a b tree ha hb
  exact ⟨by omega,tree,by omega,ha,hb⟩
#print axioms inj
end Offer
end
end Alias29.Shortage.Keys.Family
