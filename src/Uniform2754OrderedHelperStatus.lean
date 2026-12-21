import Uniform2754OrderedHelperSlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {M : Policies}
    {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Reentry.Uniform2754.HighSource
variable {p : Fin 44} {x : Ticket} {d : ℕ} {H : Ticket → Prop}



open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional
open Continuing (tickets)








def statusChoice (j lag : ℕ) : Status → Choice
  | .centered => .center lag
  | .pending => .single (fun _ => True) (usedRate (1/2048))
  | .released a l rad _ => .single (fun _ => True)
      (usedRate (releaseRate lag (j+1+lag) (4*a+l+1) rad))

def statusSet (k : Fin 3) (A : Finset (Core k)) (j lag : ℕ) (st : Status)
    (x : Ticket) (r : ℕ) :=
  if st=.centered then phase k A (Event.path k x) (j+1) lag r else A

theorem Slot.unmarked {st : Status} (e : Slice k A w j P st)
    (one : (population k A).Nonempty)
    (short : lag ≤ 3) (lo : 26 ≤ j) (hi : j+1+lag ≤ 32) :
    Slot w j (j+1+lag) k A (statusChoice j lag st) (statusSet k A j lag st) := by
  cases st with
  | centered => exact Slot.center e one short hi
  | pending =>
    refine Slot.single one _ _ ?_
    exact fun _ pre _ _ => groupedPending (prefixSlice e pre) (by omega) hi
  | released a l rad paid =>
    refine Slot.single one _ _ ?_
    obtain ⟨u,hu⟩ := one
    exact fun _ pre _ _ => groupedReleased e ⟨_,inPopulation.mp hu⟩ hi pre

theorem Slot.marked {δ : ℕ} {ξ : ℤ} (one : (population k A).Nonempty)
    (h : Closed (routeOf k) A (j+1+i))
    (lo : 26 ≤ j) (hi : j+1 ≤ 32) (first : j+1 ≤ s) (late : s ≤ j+1+3)
    (small : i ≤ 8) (outer : ξ < size i)
    (wait : δ=9 ∨ δ=10) (far : ξ=0 → δ=9)
    (marks : ∀ y∈A,markAt (routeOf k y) w j i ξ) :
    Slot w j s k A (.single (fun b => b=false) (laneFee j s i δ)) (fun _ _ => A) :=
  Slot.single one _ _ fun _ pre _ _ =>
    groupedMarkerNormal h lo hi first late small outer wait far marks pre
#print axioms Slot.unmarked
#print axioms Slot.marked
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
