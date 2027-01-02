import ReaderPMQuarter2752
import Uniform2754ImagesDomain

/-! The temporary quarter mask preserves the entire deep readout,
including replies selected adaptively within the deep domain. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf Alias29.U2754.Images
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
attribute [local irreducible] Bank.book

variable {D : Finset Query}

theorem quarter_book (hb : Bank.book ⊆ D) :
    ∀ r, isQuarter r → ringQuery r ∈ D :=
  fun _ _ => hb (Bank.included rfl)

theorem deep_read (f : Tab D) (q : ↥D) (c : DCell)
    (h : cellVal c = q.val.2.toNat) : mask f q = f q := by
  unfold mask
  apply if_neg
  rintro ⟨r,valid,eq⟩
  have row := deep_row c
  have one := ring_row r
  rw [valid.2.1] at one
  have val : (ringQuery r).2.toNat = r.packet := by
    simp only [ringQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.bound]
  rw [h,← eq,val,one] at row
  exact (by decide : ¬ 2 ≤ (1 : Fin 2).val) row

abbrev DeepDomain (D : Finset Query) :=
  {q : ↥D // ∃ c : DCell, cellVal c = q.val.2.toNat}

theorem mask_deep (f : Tab D) :
    (fun q : DeepDomain D => mask f q.val) = fun q => f q.val := by
  funext q
  obtain ⟨c,h⟩ := q.property
  exact deep_read f _ c h

theorem compute_deep {Y : Type} (compute : (DeepDomain D → BitVec 256) → Y) (f : Tab D) :
    compute (fun q => mask f q.val) = compute (fun q => f q.val) :=
  congrArg compute (mask_deep f)

#print axioms quarter_book
#print axioms deep_read
#print axioms mask_deep
#print axioms compute_deep
end
end Uniform2752.Reader.PM
