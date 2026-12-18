import Uniform2754ChainRepairGapMoment
import Uniform2754ChainRepairGapSweep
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


namespace Forest
variable {i : Fin 63}
theorem trackLoose {d : ℕ} (hd : 0 < d) (k : Fin 3) (x : Ticket) (m : Mode 0) :
    loose d (track k x 0 m) := by
  intro y z e u q
  have f : Event.owner k z=Event.owner k y := congrArg
    (fun v => Event.owner k (v,y.2)) e.symm
  rcases m with _|(_|⟨a,b⟩)
  · exact Ne.symm (fun h => q (f.symm.trans h.symm))
  · exact ⟨fun t h => by rw [←samePath k e];exact q.1 t h,
      (digitEq (x:=y) (y:=z) (i:=0) u hd).symm.trans_lt q.2⟩
  exact Fin.elim0 a

theorem rootPaid (lo : 29 ≤ n) (hi : n ≤ 73) (w : WindowPlan 0 i) (hw : w.depth ≤ 11)
    {v : ℕ → ℕ} (cert : Plan.Projected n B v) (cut : 12 ≤ B)
    {p : ℚ} {m : ℕ} (route : Route n 1 m p) (start : 1 ≤ m) (stop : m ≤ B)
    {c o A : ℚ} (hc : 1 ≤ c) (ho : 0 ≤ o) (ha : 0 ≤ A)
    (roll : ∀ b,2*initialRate topHist 8 (Event.width k) n b (degreeScale k.val 1) ≤ A*o^b)
    (Z : Scale) (zero : ∀ r,Z.V r 0=0) (W : ℕ → ℚ)
    (layout : ∀ b ≤ n,b≠1 → ∃ (T : Finset Layout) (x : ℚ),
      let F := coarse k (by omega : 0<n) (by decide : 0<26) w hw
      (∀ z,key F z∈T) ∧ 0 ≤ x ∧ 0 < x^b ∧
      A*cost F T c o x (Grouped.read Z b) / x^b ≤ W b) :
    c^(need n 12 w.depth w.width)*occurrenceCost (lengthEvent 0 i) k n ≤
      Load.unitCap k * Grouped.linear (Coins.Integers.census v) 12 B m p n W := by
  have hn : 0<n := by omega
  let F := coarse k hn (by decide : 0<26) w hw
  let D := coarseRate k hn (by decide : 0<26) w hw
  refine (covered F hc (coarseReach k hn (by decide) w hw)).trans (mul_le_mul_of_nonneg_left ?_ (Load.capPos k))
  refine Grouped.projected univ (entry F) hc cert lo hi ?_ ?_ Z zero route start stop cut ?_
  · intro z _
    exact looseObs (j:=0) (k:=k) (by omega) ((label F z).1.val)
  · intro z _ a
    exact trackLoose (d:=B/4) (by omega) k (witnessCell (label F z).1) ((label F z).2 a)
  intro b m h
  obtain ⟨T,x,t,hx,nz,e⟩ := layout b m h
  exact (sweep F D T t hc ho ha hx (fun d => (rootRoll (k:=k) hn w hw d).trans (roll d))
    Z b nz).trans e
#print axioms rootPaid
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

