import Uniform2754SmallDueMenu
import Uniform2754SmallDueSeal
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
section
variable {i : Fin 3} {n : ℕ} {d : Fin 4} {m : Mask} {g : Fin n → Status}
    {r : Fin n → Choice} {p : Pick (Fin n)} {choose : Guide}

open Duty
variable {Y : PriceBook n} {incoming first : Bool}

def payment (choose : Guide) (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Pick (Fin n)) (incoming first : Bool) (Y : PriceBook n) :=
  ∀ m ∈ Duty.selected d incoming first, ∀ x : Bits 4,
    let l := Partial.due incoming d m
    ∀ a : Paired.Labeling l (Fin n), ∀ w : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked w) →
      History2754Arrival.count g (Paired.picked w) < 26+l.card*2 →
      payable choose i n d m g (Paired.picked w) Y

theorem quotedBound (lim : n ≤ 28) (pay : payment choose i d g p incoming first Y)
    (mem : m ∈ Duty.selected d incoming first) (x : Bits 4) :
    Duty.quoted (Event.width i) 26 (netComputed choose i n d) g (Partial.due incoming d m) m x p ≤
    Duty.quoted (Event.width i) 26 (menuCost Y) g (Partial.due incoming d m) m x p := by
  unfold Duty.quoted Paired.base
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro w _
  apply sum_le_sum
  intro z _
  dsimp only
  split
  · rename_i hp
    apply mul_le_mul_of_nonneg_left
    · unfold History2754Arrival.kept
      split
      · rename_i small
        exact mul_le_mul_of_nonneg_left (dutyPlainPrice lim (pay m mem x a w hp small)) (nonnegAvg _)
      exact le_rfl
    apply prod_nonneg
    intro j _
    unfold Paired.basePrice;split <;> positivity
  exact le_rfl

theorem paymentBound (lim : n ≤ 28) (pay : payment choose i d g p incoming first Y) :
    terminalPanel (Event.width i) 26 d (netComputed choose i n d) incoming first g p ≤
    terminalPanel (Event.width i) 26 d (menuCost Y) incoming first g p := by
  apply avgMono
  intro x
  apply max_le_max le_rfl
  exact sum_le_sum fun m hm => quotedBound lim pay hm x
#print axioms paymentBound
end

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
