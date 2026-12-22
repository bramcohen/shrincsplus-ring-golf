import Uniform2754ChainLateProofSatWindowCheck
import Uniform2754ChainLateProofSatBilling
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Billing
open Sparse
noncomputable section
set_option maxHeartbeats 2200000

/-- The displacement index only proposes an address. Both the row key and
the price at that address are checked before the price is used. -/
structure Catalog where
  locate : ℕ → ℕ
  size : ℕ
  keys : ℕ
  bits : ℕ
  amounts : ℕ

def Catalog.key (C : Catalog) (j : ℕ) := decodeKey (_root_.Uniform2754.DirectKernel.slice 32 j C.keys)

def Catalog.amount (C : Catalog) (j : ℕ) := _root_.Uniform2754.DirectKernel.slice C.bits j C.amounts

def source (P : PartialPage) (r : RowKey) :=
  if r.age = 0 then P.kept r.i r.w else P.other r.i r.w.k r.w.x

def Catalog.validAt (C : Catalog) (P : PartialPage) (j : ℕ) :=
  source P (C.key j) = some (C.amount j)

instance (C : Catalog) (P : PartialPage) : DecidablePred (C.validAt P) := by
  intro j
  unfold Catalog.validAt
  infer_instance

def Catalog.get (C : Catalog) (r : RowKey) : Cell :=
  let j := C.locate r.code
  if j < C.size ∧ C.key j = r then some (C.amount j) else none

def Catalog.page (C : Catalog) : PartialPage where
  kept i w := C.get ⟨i,0,w⟩
  other i k x := C.get ⟨i,1,⟨k,x,0,0,0,0,0⟩⟩

theorem Catalog.agrees {C : Catalog} {P : PartialPage}
    (valid : ∀ j < C.size, C.validAt P j) (r : RowKey) {v : ℕ}
    (h : C.get r = some v) : source P r = some v := by
  simp only [get] at h
  split at h
  · rename_i hit
    have eq := valid _ hit.1
    unfold validAt at eq
    rw [hit.2,h] at eq
    exact eq
  contradiction

theorem Catalog.sound {C : Catalog} {P : PartialPage} {S : Sheet}
    (valid : ∀ j < C.size, C.validAt P j) (ok : Checks P S) : Checks C.page S := by
  constructor
  · intro i w v h
    exact ok.left i w v (agrees valid ⟨i,0,w⟩ h)
  intro i k x v h
  exact ok.right i k x v (agrees valid ⟨i,1,⟨k,x,0,0,0,0,0⟩⟩ h)

#print axioms Catalog.sound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Billing
