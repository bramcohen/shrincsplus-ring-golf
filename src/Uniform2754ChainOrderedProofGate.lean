import Uniform2754ChainOrderedProofSchedule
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


def premium (d : ℤ) : ℕ := min 2 (d.natAbs-1)

def cutoff (s lag r : ℕ) (d : ℤ) : ℕ :=
  if s-4 < r then (if lag=0 then 9-premium d else 7+lag)
  else if s-8 < r then 5+lag-premium d else 0

def active (s m : ℕ) :=
  univ.filter fun a : Fin n => a ∉ v.C ∧
    (a ∈ v.R → cutoff s (s-(j+1)) (v.r a) (v.d a) ≤ m)

theorem cutoffAge (s r l m : ℕ) (d : ℤ) (lo : -4 ≤ d) (hi : d ≤ 4)
    (dt : j+1 ≤ s) (time : r ≤ j+1) (fit : l+2 ≤ m) (short : m ≤ 10)
    (z : ℕ) (zh : z < 2^(j+1-r)) (endp : 0 < j+1-r → 0 < z)
    (touch : Reentry.Uniform2754.HighSource.release (j+1-r) l z d) :
    cutoff s (s-(j+1)) r d ≤ m := by
  have b : 10 ≤ j+1-r+l+premium d := by
    by_cases e : j+1-r+l ≤ 9
    · obtain ⟨p,q,w⟩ := releaseAge lo hi e zh endp touch
      unfold premium
      by_cases h : d.natAbs ≤ 1
      · have := w h;omega
      by_cases b : d.natAbs ≤ 2
      · have := q b;omega
      omega
    omega
  have c : premium d ≤ 2 := min_le_left ..
  unfold cutoff
  split_ifs <;> omega

theorem eligible (s : ℕ) (dt : j+1 ≤ s) (hh : h ≤ 11) (short : xs.length ≤ 10)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs) :
    owners xs ⊆ active v s xs.length := by
  intro a ha
  obtain ⟨m,q,_⟩ := headSpec a ha
  have mark := (Cover.Band.Trail.after _ e _ m).1.2
  have fit := Cover.levels e hh _ m
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro c
    have ce : (Event.tapes k b).pos (heads xs a).key (j+1)=(Event.path k x).site (j+1) := by
      rw [q]
      exact v.center a c _ (hb a)
    have g := centerTooLate ce mark
    omega
  intro r
  obtain ⟨_,time,lo,hi⟩ := v.valid a r
  have site := v.site a r _ (hb a)
  rw [q] at mark
  obtain ⟨z,u,t,g⟩ := physicalRelease time site mark
  exact cutoffAge s _ _ _ _ lo hi dt time fit short z u t g
#print axioms eligible
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
