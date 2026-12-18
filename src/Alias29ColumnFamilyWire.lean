import Alias29SrWire
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
set_option exponentiation.threshold 10000
structure Location where
  kind : Nat
  l : Nat
  tree : Nat
  idx : Nat
  height : Nat
  n : Nat
  a : FieldTree.Node
  b : FieldTree.Node

namespace Location
def ok (x : Location) := x.kind < 16 ∧ x.l < 16 ∧ x.tree < 2^64 ∧ x.idx < 4096 ∧ x.height < 32 ∧ x.n < 128
def query (x : Location) := wireCircuit 1 (by decide) x.kind x.l x.tree x.idx x.height x.n [x.a,x.b]
def tag (x : Location) :=
  x.kind*256 + x.l*4096 + x.idx*2^16 + x.height*2^28 + x.n*2^33 + (x.a.toNat/2^128+2*(x.b.toNat/2^128))*2^40
theorem header {x : Location} (h : x.ok) : (unpackWord x.query.2 0).toNat = x.tag := by
  have a := x.a.isLt
  have b := x.b.isLt
  obtain ⟨u,v,_,i,j,k⟩ := h
  rw [query,wireCircuit,query_word _ _ _ (by decide : 0 < 8*1)]
  simp only [ite_true,packHdr0,TAG_CIRCUIT,hiMaskOf_pair,hiBitNat,BitVec.toNat_ofNat,tag]
  omega
theorem low {x : Location} (h : x.ok) : qLow x.query = x.kind*256 + x.l*4096 := by
  rw [qLow,header h,tag]
  unfold ok at h
  omega
theorem inj {x y : Location} (a : x.ok) (b : y.ok) (e : x.query = y.query) : x = y := by
  have u := (header a).symm.trans ((congrArg (fun q : Query => (unpackWord q.2 0).toNat) e).trans (header b))
  have ell := x.a.isLt
  have err := x.b.isLt
  have yell := y.a.isLt
  have yerr := y.b.isLt
  unfold tag at u
  unfold ok at a b
  have m (i : Nat) (hi : i < 8) := congrArg (fun q : Query => unpackWord q.2 i) e
  have tree := congrArg BitVec.toNat (m 1 (by decide))
  simp only [query,wireCircuit,query_word _ _ _ (by decide : 1 < 8*1),if_neg (by decide : (1:Nat) ≠ 0),
    ite_true,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.2.2.1,Nat.mod_eq_of_lt b.2.2.1] at tree
  have limb (i : Nat) (hi : i < 8) (p : i ≠ 0) (r : i ≠ 1) :
      nodesPayloadWord [x.a,x.b] (i-2) = nodesPayloadWord [y.a,y.b] (i-2) := by
    have t := m i hi
    simp only [query,wireCircuit,query_word 1 (by decide) _ (show i < 8*1 from hi),if_neg p,if_neg r] at t
    exact t
  have ha : x.a = y.a := Site.limbs (by omega)
    (limb 2 (by decide) (by decide) (by decide)) (limb 3 (by decide) (by decide) (by decide))
  have hb : x.b = y.b := Site.limbs (by omega)
    (limb 4 (by decide) (by decide) (by decide)) (limb 5 (by decide) (by decide) (by decide))
  cases x; cases y
  simp only [Location.mk.injEq]
  simp only at u a b tree ha hb
  exact ⟨by omega,by omega,tree,by omega,by omega,by omega,ha,hb⟩
#print axioms inj
end Location
end
end Alias29.Shortage.Keys.Family
