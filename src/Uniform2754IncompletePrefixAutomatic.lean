import Uniform2754IncompletePrefixSource
import Uniform2754IncompletePrefixPinned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Source
variable (d : Source q) {h : ℕ}

def hit (k : Fin 3) (j : Fin 44) (L : ℕ) (i : Fin q) (z : Spot) (x : Ticket) :=
  (d.stem k j L).H i x ∧ OrbitLimits.matched d.frame k (j.val+1+11) L z x

def rate (k : Fin 3) (j : Fin 44) (L : ℕ) (i : Fin q) (z : Spot) : ℚ :=
  if i ∈ Uniform2754.HighSource.names d.marks then
    if e : ∃ x, d.hit k j L i z x then
      let path := Event.path k e.choose
      let a := stopDate j d.marks i
      pinPrice a (j.val+1) (path.site a) (path.site (j.val+1+11+z.1)) z
    else 0
  else 1/2048

theorem rateNN (i : Fin q) (z : Spot) : 0 ≤ d.rate k j L i z := by
  unfold rate
  split_ifs <;> first | positivity | unfold pinPrice; positivity

theorem rates (ok : d.Ready k j) (time : j.val+1+11+h ≤ 46) :
    (d.stem k j L).Rates k (j.val+1) (slotsHere L h) (d.rate k j L) := by
  refine pinnedRates (u:=d.stem k j L) (stopDate j d.marks)
    (release (r:=d.sample) (by omega) d.early ok.prior)
    (stopped d.early) time _ (d.rateNN) ?_
  intro i z _ x hx m
  by_cases old : i ∈ Uniform2754.HighSource.names d.marks
  · have e : ∃ x, d.hit k j L i z x := ⟨x,hx,m⟩
    have eq := FrameOf.siteUnique (show d.frame.atSite z.1 _ _ from m.2.2)
      e.choose_spec.2.2.2
    right
    refine ⟨(Event.path k e.choose).site (stopDate j d.marks i),
      fun y hy => pinned old hy e.choose_spec.1,?_⟩
    rw [rate,if_pos old,dif_pos e,eq]
  left
  rw [rate,if_neg old]
  simp only [age,stopDate,latest,dif_neg old]
  rw [min_eq_left (by omega)]
  norm_num

#print axioms rates
end Stem.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
