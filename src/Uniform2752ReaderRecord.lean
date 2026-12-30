import Uniform2752SecurityImages2752

/-! Private coordinates for the decision bit. The table component
contains only the union of the sets read by the mask. It is separate
from any exposed tag, including the record in RowsPremise. -/
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open Alias29.U2754.Images (RawTable gather)
open ShrincsGolf
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1900000

variable {K : Type}

abbrev FineRecord (D : Finset Query) (K : Type) :=
  K × (↥(readCells (layoutDeep D)) → Ans)

def fineMap (D : Finset Query) (κ : SecretKey → K) : RecordMap D K (FineRecord D K) κ where
  recB z := (κ z.2.1,fun i => z.2.2 i.val)
  rec_key _ _ h := congrArg Prod.fst h
  rec_cells _ _ h d hd := congrFun (congrArg Prod.snd h) ⟨d,hd⟩

def referenceTable : RawTable := gather (fun _ => 0)

variable {D : Finset Query}

/-- Reconstruct the four rows from the key record. The representative
only serves to evaluate a row at a key. No distribution is put on it. -/
structure RowFactors (κ : SecretKey → K)
    (Ut : RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → SecretKey → OwnerRow (layoutDeep D)) where
  rep : K → SecretKey
  top : Ut = fun _ sk => Ut referenceTable (rep (κ sk))
  suffix : Us = fun _ sk => Us referenceTable (rep (κ sk))
  branch : Ub = fun _ sk => Ub referenceTable (rep (κ sk))
  owner : Uo = fun _ sk => Uo referenceTable (rep (κ sk))

def fixedFactors
    (Ut : UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : OwnerRow (layoutDeep D)) :
    RowFactors (D := D) (fun _ => ()) (fun _ _ => Ut) (fun _ _ => Us)
      (fun _ _ => Ub) (fun _ _ => Uo) :=
  ⟨fun _ => 0,rfl,rfl,rfl,rfl⟩

theorem fine_minimal (κ : SecretKey → K) {B : Type} (r : RecordMap D K B κ)
    (x y) (e : r.recB x = r.recB y) :
    (fineMap D κ).recB x = (fineMap D κ).recB y :=
  Prod.ext (r.rec_key x y e) (funext fun i => r.rec_cells x y e i.val i.property)

end
end Uniform2752.Reuse.Mask
