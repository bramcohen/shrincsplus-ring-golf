import Uniform2754SmallDuePayment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

variable {i : Fin 3} {n : ℕ} {d : Fin 4} {m : Mask} {g : Fin n → Status}
    {r : Fin n → Choice} {p : Pick (Fin n)} {choose : Guide}

open Duty
variable {Y : PriceBook n} {incoming first : Bool}

abbrev QuotesByLoad := Bands.Cohorts.ChainRim.Menus

def costCheck (choose : Guide) (D : QuotesByLoad) (i : Fin 3) (n : ℕ)
    (d : Fin 4) (incoming first : Bool) (g : Fin n → Status) (w : Window) :=
  ∀ p, Paired.weight g (Event.width i) 7 p ≠ 0 →
    ∃ Y, payment choose i d g p incoming first Y ∧
      terminalPanel (Event.width i) 26 d (menuCost Y) incoming first g p ≤
      D i n d incoming first w (Paired.load p false) (Paired.load p true)

def invoice (choose : Guide) (D : QuotesByLoad) :=
  ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d,
    (∀ incoming g w, LegalFits 7 g w → costCheck choose D i n d incoming false g w) ∧
    (∀ g, Well 7 g → costCheck choose D i n d false true g (Duty.start (detail 7 g)))

theorem verifyInvoice {D : QuotesByLoad} (h : invoice choose D) :
    Bands.Cohorts.ChainRim.MenuChecks choose D := by
  intro i n lo hi d
  obtain ⟨a,b⟩ := h i n lo hi d
  constructor
  · intro incoming g w fit p v
    obtain ⟨Y,pay,cost⟩ := a incoming g w fit p v
    exact (paymentBound hi pay).trans cost
  intro g hg p v
  obtain ⟨Y,pay,cost⟩ := b g hg p v
  exact (paymentBound hi pay).trans cost

theorem fromInvoice {D : QuotesByLoad} (h : invoice choose D) :
    Bands.Cohorts.ChainRim.Due choose (Bands.Cohorts.ChainRim.deck
      (Bands.Cohorts.ChainRim.continuation D) (Bands.Cohorts.ChainRim.onLast D)) :=
  Bands.Cohorts.ChainRim.dutyMenus (verifyInvoice h)
#print axioms fromInvoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
