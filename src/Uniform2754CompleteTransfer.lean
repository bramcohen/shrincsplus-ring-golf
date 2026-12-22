import Uniform2754CompletePlacement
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

open Reentry.Paired Reentry.Partial
variable {p : Fin 44} {m : Fin 8} {g : List Tile}

abbrev Score (n : ℕ) := Ticket → Region n → Bucket n × Ticket → ℚ

def fee (k : Fin 3) (p : Fin 44) (h : g.length ≤ n) (hn : 0 < n)
    (F : Score n) (v : Ticket) :=
  avg (fun x => (n.descFactorial g.length : ℚ) *
    ∑ R ∈ regions k hn p.isLt x,
      batchPrice (populationBatch (representative k hn p.isLt x R) (fixedMarks g h))
        (F x R) v)

/-- A single positive charge per prefix region may be used for all
departures. The physical slot is exchanged precisely on survival. -/
theorem transfer (hi : p.val ≤ 27) (small : m.val < 7)
    (mem : g ∈ filtered k n p.val m.succ) (h : g.length ≤ n) (hn : 0 < n)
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
  have sz : m.succ.val < 8 := by rw [Fin.val_succ];omega
  have gen := (nearSlot mem sz).2.1
  have last : p.val+1+generation g < 46 := by omega
  have legal := (mem_filter.mp mem).2.1
  have bound := carrierBridge hi small mem (fun _ z => fee k p h hn F z)
  simp only [avgConst] at bound
  apply bound
  intro d hd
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

#print axioms transfer
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
