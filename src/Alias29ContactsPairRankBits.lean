import Alias29ContactsPairChannels
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
def bitTuple : Masks.Mask ≃ Bool × Bool × Bool × Bool where
  toFun m := (m 0,m 1,m 2,m 3)
  invFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  left_inv m := by funext i; fin_cases i <;> rfl
  right_inv := by rintro ⟨i,j,k,l⟩;rfl

def trio (F : Bool → Bool → Bool → ℕ) :=
  F true true true + F true true false + (F true false true + F true false false) +
  (F false true true + F false true false + (F false false true + F false false false))

def fromBits (x : Masks.Mask) := masksEquiv.symm x
theorem demandBits (i a c r s : Bool) :
    needMask i (fromBits ![a,c,r,s]) = fromBits ![i,a,c,r] := by
  ext z
  fin_cases z <;> simp [needMask,fromBits,masksEquiv]

theorem splitPending (i out : Bool) (F : Mask → Mask → ℕ) :
    (∑ w : Mask, if pending w=out then F (needMask i w) w else 0) =
      trio (fun a c r => F (fromBits ![i,a,c,r]) (fromBits ![a,c,r,out])) := by
  rw [←Equiv.sum_comp (masksEquiv.trans bitTuple).symm]
  simp only [Fintype.sum_prod_type,Equiv.symm_trans_apply]
  have z (a c r s) : pending (fromBits ![a,c,r,s]) = s := by
    simp [pending,fromBits,masksEquiv]
  change (∑ a,∑ c,∑ r,∑ s, if pending (fromBits ![a,c,r,s])=out then
    F (needMask i (fromBits ![a,c,r,s])) (fromBits ![a,c,r,s]) else 0) = _
  simp only [z,demandBits,sum_ite_eq',mem_univ,if_true,Fintype.sum_bool,trio]

def simpleLine (m : Masks.Mask) (P T : ℕ) (a : Fin 3) :=
  if m 0 || m 1 || m 2 || m 3 then (if a=2 then P+T else 0)
  else if a=0 then 8*T else if a=1 then 4*(P-T) else 0

theorem simpleLineEq (m : Masks.Mask) (P T : ℕ) (a : Fin 3) :
    lineItem (fromBits m) P T a = simpleLine m P T a := by
  have y : (fromBits m).Nonempty ↔ (m 0 || m 1 || m 2 || m 3)=true := by
    simp [fromBits,masksEquiv,Finset.Nonempty,Fin.exists_fin_succ,or_assoc]
  simp only [simpleLine,lineItem,y]
#print axioms splitPending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
