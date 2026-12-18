import Uniform2754ChainOrderedProofBit
import Uniform2754ChainLateProofPopulation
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

theorem stablePrefix (a : Fin n) : Exposed k (j+1) (v.H a) := by
  rcases mem_union.mp (v.all a) with m|m
  · rcases mem_union.mp m with r|u
    · exact (v.stable a r).later (v.valid a r).2.1
    rw [v.untouched a u]
    intro c _ l y z e
    have eq : Event.owner k (Wide.replace y c z)=Event.owner k y :=
      Fin.ext (congrArg (fun z : Fin 64 => z.val % Event.width k) (Wide.owner y c z))
    exact eq ▸ e
  exact v.stay a m

def marked (xs : List (Cover.Mark (Fin n))) (a : Fin n) (y : Ticket) :=
  v.H a y ∧ ∀ z ∈ xs, z.key=a → matchesAt k (Event.path k x) j z y

theorem historyMarked (xs : List (Cover.Mark (Fin n))) :
    Reentry.Uniform2754.HighSource.history (marked v xs) =
    fun c => Reentry.Uniform2754.HighSource.history v.H c ∧
      Reentry.Uniform2754.HighSource.shape k (Event.path k x) j xs c := by
  funext c
  apply propext
  exact ⟨fun h => ⟨fun a => (h a).1, fun z hz => (h z.key).2 z hz rfl⟩,
    fun e a => ⟨e.1 a,fun z hz eq => eq ▸ e.2 z hz⟩⟩

theorem markedBound (hh : h ≤ 11) (last : j+h ≤ 46)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs) :
    probability (Reentry.Uniform2754.HighSource.history (marked v xs)) ≤
    probability (Reentry.Uniform2754.HighSource.history v.H) * Reentry.Uniform2754.HighSource.sizeFactor xs.length *
      ∏ a ∈ owners xs, v.unit a := by
  rw [historyMarked]
  exact v.upper hh last hb e xs (fun _ h => h)

theorem markedFree (e : realization k x j h b xs) (last : j+h ≤ 46)
    (a : Fin n) (d : ℕ) (bound : ∀ z ∈ xs, z.key=a → z.i ≤ d) :
    Exposed k (j+1+d) (marked v xs a) := by
  intro c hc l y z t
  refine ⟨stablePrefix v a c (by omega) l y z t.1,?_⟩
  intro p hp eq
  have := bound p hp eq
  have le : p.i < h := (Cover.Band.Trail.after _ e _ hp).1.1
  unfold matchesAt
  rw [Wide.start _ _ _ _ (by omega) (by omega)]
  exact t.2 p hp eq
#print axioms markedBound
#print axioms markedFree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
