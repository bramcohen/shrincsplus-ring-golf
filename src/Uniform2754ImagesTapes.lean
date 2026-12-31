import Uniform2754ImagesBands
import Uniform2754CallsTapeTypes
import Alias29ColumnFamilyLayout
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Alias29.Shortage Alias29.Shortage.Keys
open Alias29.U2754.Digest (X)
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000

abbrev B1 := Alias29.S1 X
abbrev B2 := Alias29.S2 X
abbrev B3 := Alias29.S3
abbrev Slots := TopSites ⊕ (B1 × Block 0) ⊕ (B2 × Block 1) ⊕ (B3 × Block 2)
structure Tips where
  t : Leaves
  a : B1 → Family.Leaves
  b : B2 → Family.Leaves
  c : B3 → Family.Leaves

def rows (v : Tips) : Rows 0 3 Slots :=
  append (single (top v.t) (by decide))
    (append (single (lower (i:=0) (by decide) ⟨Family.branchID,Family.branch_inj⟩
        Family.l1.limit v.a) (by decide))
      (append (single (lower (i:=1) (by decide) ⟨Family.tailID,Family.tail_inj⟩
          Family.l2.limit v.b) (by decide))
        (single (lower (i:=2) (by decide) ⟨Fin.val,Fin.val_injective⟩
          Family.l3.limit v.c) (by decide)) (by decide) (by decide))
      (by decide) (by decide))
    (by decide) (by decide)

def unpack (A : Type) (i : ℕ) : (A × Block i → Ans) ≃ (A → Hypertree.Tape i) where
  toFun f a := parse i (fun j => f (a,j))
  invFun g x := (parse i).symm (g x.1) x.2
  left_inv f := funext fun ⟨a,j⟩ => congrFun ((parse i).symm_apply_apply _) j
  right_inv g := funext fun a => (parse i).apply_symm_apply (g a)

def pair {A B C E : Type} (f : (A → Ans) ≃ C) (g : (B → Ans) ≃ E) :
    (A ⊕ B → Ans) ≃ C × E :=
  (Equiv.sumArrowEquivProdArrow _ _ Ans).trans (Equiv.prodCongr f g)

def decode : (Slots → Ans) ≃ Hypertree.TopTable × Fixed.Forest :=
  pair (assign (tr 3)) (pair (unpack B1 0) (pair (unpack B2 1) (unpack B3 2)))
#print axioms rows
#print axioms decode
end
end Alias29.U2754.Images.Bank
