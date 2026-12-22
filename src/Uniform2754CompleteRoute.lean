import Uniform2754CompleteCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

namespace Auxiliary

open Reentry.Partial Reentry.Paired
variable {g : List Tile} {p : Fin 44} {m : Fin 9}

/-- A single positive charge per prefix region may be used for all
departures. The physical slot is exchanged precisely on survival. -/
theorem routeTransfer (legal : Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.fits g)
    (last : p.val+1+generation g < 46) (h : g.length ≤ n) (hn : 0 < n)
    (near : Fin g.length) (key : g.get near = (generation g,size (generation g)))
    (F : Score n)
    (pay : ∀ d ≤ generation g, ∀ x, ∀ R ∈ regions k hn p.isLt x,
      let y := force p.val d (len (generation g) d) x
      ∀ a ∈ Fintype.piFinset
        (populationBatch (representative k hn p.isLt x R) (fixedMarks g h)),
      Masks.ind (Reentry.Uniform2754.HighSource.suffix k n y p.val a) ≤
        avg (fun z => F x R (place (Fin.castLEEmb h near) p (generation g) d k y a
          (force p.val d (len (generation g) d) z)))) :
    avg (drawPrice k n p.val g) ≤ avg (fee k p h hn F) := by
  rw [←stopped_eq p.val (generation g) _ last.le,
    ←stopped_eq p.val (generation g) (fee k p h hn F) last.le]
  apply sum_le_sum
  intro d hd'
  have hd := Nat.le_of_lt_succ (mem_range.mp hd')
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold fee
  rw [Paired.swapAvg (fun z x => (n.descFactorial g.length : ℚ) *
    ∑ R ∈ regions k hn p.isLt x,
      batchPrice (populationBatch (representative k hn p.isLt x R) (fixedMarks g h))
        (F x R) (force p.val d (len (generation g) d) z))]
  apply avgMono
  intro x
  refine (forcedRegions h hn p.isLt legal x d (len (generation g) d)).trans ?_
  rw [avgTimes, LateCount.meanSum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun R hR =>
    regionCharge (representative k hn p.isLt x R) h near key last d _ (F x R)
      (pay d hd x R hR)

/-- The post-release score applies to triples as well as larger routes. -/
theorem routeCost (legal : Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.fits g)
    (last : p.val+1+generation g < 44) (h : g.length ≤ n) (hn : 0 < n)
    (near : Fin g.length) (key : g.get near = (generation g,size (generation g))) :
    avg (drawPrice k n p.val g) ≤
      avg (fee k p h hn (carrierScore (Fin.castLEEmb h near) p (generation g) k)) := by
  apply routeTransfer legal (by omega) h hn near key
  intro d hd x R _ y a ha
  have mark := nearStart (representative k hn p.isLt x R) h near key a ha
  rw [←avgConst (A:=Ticket) (Masks.ind _)]
  apply avgMono
  intro z
  exact indicMono (placedTest _ last hd a z mark)

def routePrice (k : Fin 3) (n : ℕ) (p : Fin 44) (g : List Tile) :=
  if h : g.length ≤ n then
    if hn : 0 < n then
      if key : ∃ i : Fin g.length, g.get i = (generation g,size (generation g)) then
        avg (fee k p h hn (carrierScore (Fin.castLEEmb h key.choose) p (generation g) k))
      else 0
    else 0
  else 0

theorem routePriceBound (short : m.val < 8) (mem : g ∈ filtered k n p.val m)
    (last : p.val+1+generation g < 44) :
    avg (drawPrice k n p.val g) ≤ routePrice k n p g := by
  obtain ⟨sz,_,near⟩ := nearSlot mem short
  unfold routePrice
  by_cases h : g.length ≤ n
  · have hn : 0 < n := by omega
    have key := List.mem_iff_get.mp (List.mem_of_getLast? near)
    rw [dif_pos h,dif_pos hn,dif_pos key]
    exact routeCost (mem_filter.mp mem).2.1 last h hn key.choose key.choose_spec
  rw [dif_neg h]
  change avg (fun x => drawPrice k n p.val g x) ≤ 0
  simp only [drawPrice,dif_neg h,avgConst,le_refl]

theorem pieceBound (short : m.val < 8) (last : p.val+1+(m.val+1) < 44) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n p.val m ≤ Load.unitCap k *
      ∑ g ∈ filtered k n p.val m, routePrice k n p g := by
  refine (filteredPrice p.isLt m (Or.inl short)).trans
    (mul_le_mul_of_nonneg_left ?_ (Load.capPos k))
  rw [LateCount.meanSum]
  apply sum_le_sum
  intro g mem
  have gen := (nearSlot mem short).2.1
  exact routePriceBound short mem (by omega)

#print axioms routeTransfer
#print axioms pieceBound
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
