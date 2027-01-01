import HeavyLogChronology2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open GuardPower.Exchange PhysicalRanks Target.Owners Donor
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Tips
def useful (z : ℤ) :=
  z = 0 ∨ z = 512 ∨ z = 513 ∨ z = 1024 ∨ z = -512 ∨ z = -513 ∨ z = -1024

def blocked (z : ℤ) := useful z ∨ z = 1 ∨ z = -1 ∨ z = 1023 ∨ z = -1023

def safe (v : ℤ) := (514 ≤ v ∧ v ≤ 1023) ∨ (1026 ≤ v ∧ v ≤ 1535)
def last (v : ℤ) := (258 ≤ v ∧ v ≤ 1021) ∨ (1028 ≤ v ∧ v ≤ 1536)

theorem day44 (b : Bool) (L x z : ℤ) (lo : 1 ≤ L) (hi : L ≤ 128)
    (xl : 0 ≤ x) (xu : x ≤ L) (zl : 0 ≤ z) (zu : z < 2*L)
    (ends : L = 128 → 0 < x ∧ x < L) :
    safe (1024+3*(!b).toNat*L+x-2*b.toNat*L-z) := by
  cases b <;> norm_num [safe] <;> omega

theorem day45 (b : Bool) (L x z : ℤ) (lo : 1 ≤ L) (hi : L ≤ 128)
    (xl : 0 ≤ x) (xu : x ≤ L) (zl : 0 ≤ z) (zu : z < L)
    (far : L = 1 → x = (!b).toNat) :
    last (1024+3*(!b).toNat*L+x-4*b.toNat*L-2*z) := by
  cases b <;> norm_num [last] at * <;> omega

theorem disjoint {v z : ℤ} (h : safe v) (hz : useful z ∨ z = 1 ∨ z = -1) :
    ¬ same v z := by
  unfold safe at h
  unfold useful at hz
  unfold same
  omega

theorem disjoint_last {v z : ℤ} (h : last v) (hz : blocked z) (b : Bool) :
    ¬ same v (2*z+b.toNat) := by
  unfold last at h
  unfold blocked useful at hz
  cases b <;> norm_num [same] <;> omega

end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.day44
#print axioms MarkerTerms.Tips.day45
#print axioms MarkerTerms.Tips.disjoint
#print axioms MarkerTerms.Tips.disjoint_last
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
