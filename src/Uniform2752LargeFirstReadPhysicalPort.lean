import Uniform2752LargeFirstReadCellPoint
import Uniform2752InteriorBandGross

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
namespace Board

def portPoint (w : Path) (s : ℕ) : Port → ℕ × ℕ
  | .inl false => (s,siteD w s)
  | .inl true => (s+1,siteO w s)
  | .inr k => cellPoint w s k

theorem port_injective (w : Path) (s : ℕ) : Function.Injective (portPoint w s) := by
  rintro ((_ | _) | x) ((_ | _) | y) h
  · rfl
  · simp [portPoint] at h
  · exact ((cellPoint_sep w s y).1 h.symm).elim
  · simp [portPoint] at h
  · rfl
  · exact ((cellPoint_sep w s y).2 h.symm).elim
  · exact ((cellPoint_sep w s x).1 h).elim
  · exact ((cellPoint_sep w s x).2 h).elim
  · exact congrArg Sum.inr (cellPoint_injective w s h)

def openPort (s : ℕ) : Port → Prop
  | .inl _ => True
  | .inr k => k ∈ retainedPool s

def portSet (w : Path) (s : ℕ) :=
  (univ.filter (openPort s)).image (portPoint w s)

def portPrice (w : Path) (s : ℕ) (A : Prices) (y : ℕ × ℕ) : ℚ :=
  if y ∈ portSet w s then A (Columns.Fanout.slot (Function.invFun (portPoint w s) y)) else 0

theorem port_price (w : Path) (s : ℕ) (A : Prices) (p : Port) (hp : openPort s p) :
    portPrice w s A (portPoint w s p) = A (Columns.Fanout.slot p) := by
  have mem : portPoint w s p ∈ portSet w s :=
    mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  rw [portPrice,if_pos mem,Function.leftInverse_invFun (port_injective w s) p]

theorem port_sum (w : Path) (s : ℕ) (A : Prices) (f : ℕ × ℕ → ℚ) :
    (∑ y ∈ portSet w s, portPrice w s A y * f y) =
    ∑ p ∈ univ.filter (openPort s), A (Columns.Fanout.slot p) * f (portPoint w s p) := by
  rw [portSet,sum_image (port_injective w s).injOn]
  exact sum_congr rfl fun p hp => by rw [port_price w s A p (mem_filter.mp hp).2]

#print axioms port_injective
#print axioms port_price
#print axioms port_sum
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
