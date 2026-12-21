import Uniform2754OrderedTerms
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





theorem prefixSlice {v : Contacts.Path} {st : Status}
    (h : Slice k A w j P st) (pre : Paired.Forest.Prefix (j+1) w v) :
    Slice k A v j P st := by
  refine ⟨h.closed,h.size,fun e y hy => (h.live e y hy).trans (pre.1 _ le_rfl),?_,?_⟩
  · intro e y
    rw [h.virgin e y,pre.1 0 (by omega)]
  intro a i rad mark eq
  obtain ⟨l,t,av,rel,same⟩ := h.freed a i rad mark eq
  refine ⟨l,t,av,?_,same⟩
  intro y hy
  have r := rel y hy
  unfold Released at r ⊢
  rwa [pre.1 _ (by omega)] at r

theorem groupedMarkerNormal {G δ : ℕ} {ξ : ℤ}
    (h : Closed (routeOf k) A (i+1+j))
    (lo : 26 ≤ i) (hi : i+1 ≤ 32) (first : i+1 ≤ s) (late : s ≤ i+1+3)
    (small : j ≤ 8) (outer : ξ < size j)
    (wait : δ=9 ∨ δ=10) (far : ξ=0 → δ=9)
    (marks : ∀ y∈A,markAt (routeOf k y) w i j ξ)
    {v : Contacts.Path} (pre : Paired.Forest.Prefix (i+1) w v) :
    Grouped v s G d (Event.path k) (population k A) (fun b => b=false)
      (laneFee i s j δ) := by
  refine groupedMarker h (by omega) (by omega) ?_
  intro T key sub full fixed
  obtain ⟨y,hy⟩ := full
  have mark := marks y (sub hy)
  refine fixed.normal lo hi first late small outer wait far hy ?_
  unfold markAt Reentry.Partial.frame Sibling at mark ⊢
  rw [pre.1 i (by omega),pre.2 i (by omega)] at mark
  exact mark

theorem groupedReleased {G a l : ℕ} {paid : Bool}
    (h : Slice k A w j P (.released a l rad paid))
    (one : A.Nonempty) (hi : j+1+lag ≤ 32)
    {v : Contacts.Path} (pre : Paired.Forest.Prefix (j+1) w v) :
    Grouped v (j+1+lag) G d (Event.path k) (population k A) (fun _ => True)
      (usedRate (releaseRate lag (j+1+lag) (4*a+l+1) rad)) :=
  ((provideReleased (prefixSlice h pre) one hi).tickets (by omega)).grouped
#print axioms prefixSlice
#print axioms groupedMarkerNormal
#print axioms groupedReleased
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
