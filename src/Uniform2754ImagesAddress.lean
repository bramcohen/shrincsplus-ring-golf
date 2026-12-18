import Uniform2754Images
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree ShrincsGolfCandidate.S2795.Wire ShrincsGolf
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
abbrev Address := (p : Packet) × Fin (grpCalls p.1.val p.2.2.val)
def request (seed : BitVec 128) (a : Address) : Query :=
  wirePrfHt a.1.1.val a.1.2.1.val a.1.2.2.val a.2.val seed

theorem ranges (i : Fin 4) : nGrps i.val < 4096 ∧ trees i < 2^64 := by
  fin_cases i <;> decide +kernel

theorem header (seed : BitVec 128) (a : Address) :
    (unpackWord (request seed a).2 0).toNat =
      1 + a.1.1.val * 4096 + a.1.2.2.val * 65536 + a.2.val * 268435456 := by
  have h := (ranges a.1.1).1
  have u := (sizes _ _ a.1.2.2.isLt).2.2.1
  have l := a.1.1.isLt
  have g := a.1.2.2.isLt
  have c := a.2.isLt
  unfold request wirePrfHt wirePrf
  rw [query_word _ _ _ (by decide)]
  simp only [if_true,Bool.false_eq_true,if_false,packHdr0,TAG_PRF,BitVec.toNat_ofNat]
  omega

theorem treeWord (seed : BitVec 128) (a : Address) :
    (unpackWord (request seed a).2 1).toNat = a.1.2.1.val := by
  unfold request wirePrfHt wirePrf
  rw [query_word _ _ _ (by decide)]
  exact Nat.mod_eq_of_lt (a.1.2.1.isLt.trans (ranges a.1.1).2)

theorem distinct (seed : BitVec 128) : Function.Injective (request seed) := by
  intro a b e
  have h := (header seed a).symm.trans ((congrArg (fun q : Query => (unpackWord q.2 0).toNat) e).trans (header seed b))
  have t := (treeWord seed a).symm.trans ((congrArg (fun q : Query => (unpackWord q.2 1).toNat) e).trans (treeWord seed b))
  have ga := a.1.2.2.isLt.trans (ranges a.1.1).1
  have gb := b.1.2.2.isLt.trans (ranges b.1.1).1
  have la := a.1.1.isLt
  have lb := b.1.1.isLt
  have l : a.1.1 = b.1.1 := Fin.ext (by omega)
  have g : a.1.2.2.val = b.1.2.2.val := by omega
  have c : a.2.val = b.2.val := by omega
  rcases a with ⟨⟨i,x,y⟩,z⟩
  rcases b with ⟨⟨j,u,v⟩,w⟩
  change i=j at l
  subst j
  have e₁ : x=u := Fin.ext t
  have e₂ : y=v := Fin.ext g
  subst u v
  rw [show z=w from Fin.ext c]

#print axioms distinct
end Alias29.U2754.Images
