import HeavySiteTransport2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Ledger
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories.MarkerTerms.NearArc
open Uniform2752InteriorBandRates
variable (I : Uniform2752InteriorBandRates.Inputs) (s : ℕ) (z : Bool)

open BandSites

def connection (x y : BandSites.Site) : Leg :=
  ⟨x.role.date,y.role.date,x.point.val,y.point.val⟩

def receives (p : Path) (y : BandSites.Site) :=
  if y.role = .guard then distant p y.role.date y.point.val
  else normalTarget p y.role.date y.point.val

def sends (p : Path) (t : Slot) (x : BandSites.Site) :=
  ∃ h, placed p t.val h x.point.val ∧ x.role.date = t.val+h

theorem word_reaches (x n : ℕ) (y : Fin 2049) (hit : (fiber x n y.val).Nonempty) :
    Geometry.reaches x n y.val := by
  obtain ⟨w,hw⟩ := hit
  have e := (mem_filter.mp hw).2
  unfold endpoint at e
  refine ⟨encode n w,by positivity,?_,?_⟩
  · unfold Geometry.size
    exact_mod_cast small n w
  unfold Geometry.same Geometry.size
  rw [mul_comm]
  have e' : (x*2^n+encode n w)%2049 = y.val%2049 := e.trans (Nat.mod_eq_of_lt y.isLt).symm
  exact_mod_cast e'

theorem eligible (p : Path) (t : Slot) (x y : BandSites.Site) (own : x.role.root = some t)
    (src : sends p t x) (dst : receives p y) (nz : (connection x y).delta ≠ 0) :
    Eligible x y := by
  obtain ⟨lo,hi,hit⟩ := (connection x y).support nz
  refine ⟨lo,hi,⟨t,own,?_⟩,word_reaches _ _ y.point hit⟩
  obtain ⟨h,place,date⟩ := src
  unfold receives at dst
  split at dst
  · rename_i g
    rw [if_pos g]
    have e := guard_placed_min p t.val h (connection x y) place date dst nz
    change 9 ≤ y.role.date-t.val at e
    omega
  rename_i g
  rw [if_neg g]
  have e := normal_min p t.val h (connection x y) place date dst nz
  change 10 ≤ y.role.date-t.val at e
  omega

theorem edge_bound (p : Path) (t : Slot) (x y : BandSites.Site) (own : x.role.root = some t)
    (src : sends p t x) (dst : receives p y) :
    (connection x y).delta * 2048 ≤ excess x y := by
  by_cases nz : (connection x y).delta = 0
  · rw [nz,zero_mul]
    exact excess_nonneg _ _
  rw [excess,if_pos (eligible p t x y own src dst nz),(connection x y).exact_charge nz,
    lagCharge,div_mul_cancel₀ _ (by norm_num : (2048:ℚ) ≠ 0),
    Nat.cast_sub (show 1 ≤ (2:ℕ)^(11-(connection x y).lag) from one_le_pow₀ (by decide)),Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_one] <;> exact le_rfl
end Ledger

#print axioms Ledger.word_reaches
#print axioms Ledger.eligible
#print axioms Ledger.edge_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
