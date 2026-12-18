import Uniform2754ChainOrderedProofClock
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


theorem unused (c : Clock xs) (B : Bool) (a : Fin n) (ha : a ∉ owners xs) :
    issued v c B a = v.H a := by
  funext y
  apply propext
  refine ⟨fun p => p.1.1, fun p => ⟨⟨p, ?_⟩, ?_⟩⟩
  · exact fun z hz q => (ha (q ▸ owns hz)).elim
  · exact fun q => (ha (q.symm ▸ owns c.mem)).elim

def begins (a : Fin n) := if a ∈ v.R then v.r a else if a ∈ v.U then 0 else j+1

theorem freeFresh (a : Fin n) : Exposed k (begins v a) (v.H a) := by
  unfold begins
  split
  · exact v.stable a ‹_›
  split
  · rw [v.untouched a ‹_›]
    intro c _ l y z e
    have eq : Event.owner k (Wide.replace y c z)=Event.owner k y :=
      Fin.ext (congrArg (fun z : Fin 64 => z.val % Event.width k) (Wide.owner y c z))
    exact eq ▸ e
  exact stablePrefix v a

def bill (a : Fin n) (t : ℕ) := (2:ℚ)^(11-(t-begins v a)) / 2048

theorem freshPoint (c : Clock xs) (B : Bool) (a : Fin n) (ha : a ∉ owners xs)
    (t : ℕ) (y : Site) (hi : t ≤ 46) (lo : begins v a ≤ t) :
    probability (fun z => issued v c B a z ∧ (Event.path k z).site t=y) ≤
    probability (issued v c B a) * bill v a t := by
  rw [unused v c B a ha]
  exact releasedPoint k hi y _ ⟨lo, freeFresh v a⟩
#print axioms freshPoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
