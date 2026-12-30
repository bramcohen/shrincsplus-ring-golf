import Uniform2752InteriorHistoryCut
import Uniform2752InteriorBandAllowances

/-! The numerical direct table pays only offsets 10 to 19. Earlier
values of rho need no budget: every first edge there is zero. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
open Finset BandSites RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} [Fintype ι] {f : Frame} {L : Layout ι}

def window (f : Frame) (y : Site) : Prop := 10 ≤ f.offset y ∧ f.offset y ≤ 19

theorem first_window (eq : f.t = L.first) (m : Finset ι) (hm : m ∈ L.model.Mon L.first)
    (x : ι) (hx : x ∈ m) (y : ι) (out : ¬f.window (L.atSite y)) :
    L.model.δ x y = 0 := by
  by_contra nz
  have own : (L.atSite x).role.root = some f.t := by
    rw [eq]
    exact L.owner hm hx
  have lag := (donor_window (x := L.atSite x) (y := L.atSite y) own nz).2
  apply out
  unfold window offset
  have early := f.early
  split at lag
  · rename_i g
    rw [g,Role.date] at lag ⊢
    omega
  · omega

theorem payment_cut {D : Finset Slot} {triple : Bool} {fee r : ℚ}
    (eq : f.t = L.first) (pay : f.Payment L D triple fee r) (live : ι → Prop) :
    (L.model.prune live).RankedFee L.first D r fee
      (Model.cutQuote live (fun y => f.window (L.atSite y))
        (fun y => f.quote triple (L.atSite y))) := by
  have original : L.model.RankedFee L.first D r fee
      (fun y => f.quote triple (L.atSite y)) := pay
  exact original.cut live _ (first_window eq)

#print axioms first_window
#print axioms payment_cut
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
