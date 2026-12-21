import Uniform2754OrderedPinAverage
import Uniform2754OrderedWidth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews.Pins
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

open Partial Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
variable {n : ℕ}

open _root_.Uniform2754.OrderedAssign

private theorem product_six {A B C D E F : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Nonempty F]
    (f : A → B → C → D → E → ℚ) :
    avg (fun x : A × B × C × D × E × F => f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) =
      avg (fun a => avg fun b => avg fun c => avg fun d => avg fun e => f a b c d e) := by
  simp_rw [avgProd,avgConst]

local instance : Nonempty (Core 0) := ⟨⟨⟨0,by decide⟩,fun _ => false⟩⟩
local instance : Nonempty (Event.Other 0) := ⟨⟨0,by decide⟩⟩

theorem drawn_avg (n : ℕ) : probability (check (n:=n)) =
    avg (fun u : Core 0 => avg (fun x : Fin n → Sample =>
      avg (finalMean (routeOf 0 u) (path u.1 ∘ x)))) :=
  product_six (F:=Noise n) (fun (u : Core 0) (x : Fin n → Sample)
    (r : Paired.Ranks (Fin n)) (c : Fin n → Column) (b : Column) =>
      Masks.ind (finalEight (routeOf 0 u) (path u.1 ∘ x) r b c))

theorem physical_rate (n : ℕ) : avg (terminalRate (suffix36 (n:=n) 0)) ≤
    inflation^n * dateTwelveSum table8 n := by
  rw [raw_avg]
  refine (mul_le_mul_of_nonneg_left (transfer n) (by positivity)).trans ?_
  rw [drawn_avg,times]
  refine (avgMono ?_).trans_eq (avgConst (A:=Core 0) (inflation^n * dateTwelveSum table8 n))
  intro u
  exact sample_avg n (routeOf 0 u) u.1.isLt

#print axioms physical_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews.Pins

namespace Uniform2754.PriceBridge.OrderedReserve
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews.Pins

theorem one_of_scalar (h : Scalar) : OneTerminal :=
  (physical_rate 77).trans (scalar_le h)

theorem last_of_scalar (h : Scalar) : LastEight :=
  last_of_one (one_of_scalar h)

#print axioms last_of_scalar
end Uniform2754.PriceBridge.OrderedReserve
