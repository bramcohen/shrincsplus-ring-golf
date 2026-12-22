import Uniform2754CompleteRegions
import Uniform2754ChainOrderedProofStopped
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired Reentry.Uniform2754.HighSource.Return.OrbitBill

variable {g : List Tile} {y : Ticket} {d l : ℕ}

/-- Forcing the stopping pattern does not change the target frame,
prefix obligations or digit ranks. -/
theorem forcedPast (k : Fin 3) (j d l : ℕ) (x : Ticket) :
    SamePast k j x (force j d l x) ∧ Event.digits (force j d l x) = Event.digits x := by
  induction l with
  | zero => exact ⟨⟨rfl,rfl,fun _ _ => rfl⟩,rfl⟩
  | succ l ih =>
    rw [force,setAt]
    split
    next h =>
      split
      · exact ih
      let a := force j d l x
      have turn (i : ℕ) (hi : i ≤ j) :
          Event.turn (toggle _ h a) i = Event.turn a i := by
        rw [toggleTurn,if_neg (by omega)]
      have same (i : ℕ) (hi : i ≤ j+1) :
          (Event.path k (toggle _ h a)).site i = (Event.path k a).site i := by
        induction i with
        | zero => rfl
        | succ i ind =>
          rw [Path.follows,Path.follows,ind (by omega)]
          exact congrArg _ (turn i (by omega))
      exact ⟨⟨ih.1.owner,(turn j le_rfl).trans ih.1.turns,
        fun i hi => (same i hi).trans (ih.1.sites i hi)⟩,ih.2⟩
    exact ih

theorem priorPast (q : SamePast k j x y) (same : Event.digits y = Event.digits x)
    (e : Reentry.Uniform2754.HighSource.LateCount.Full.prior k j y b) : Reentry.Uniform2754.HighSource.LateCount.Full.prior k j x b := by
  have sib (i : ℕ) (hi : i ≤ j) : Sibling (Event.path k y) i = Sibling (Event.path k x) i := by
    have dir : (Event.path k y).dir i = (Event.path k x).dir i := by
      have h := q.sites (i+1) (by omega)
      rw [Path.follows,Path.follows,q.sites i (by omega)] at h
      exact stepChoice h
    rw [Sibling,Sibling,q.sites i (by omega),dir]
  obtain ⟨hj,notD,notI,prev⟩ := e
  refine ⟨hj,?_,?_,?_⟩
  · simpa only [Direct,GoodSend,same,sib _ le_rfl] using notD
  · simpa only [Immediate,sib _ le_rfl] using notI
  intro t ht
  simpa only [Direct,GoodSend,Immediate,same,sib t ht.le] using prev t ht

theorem forcedRegions (h : g.length ≤ n) (hn : 0 < n) (hj : j < 44)
    (legal : Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.fits g)
    (x : Ticket) (d l : ℕ) :
    drawPrice k n j g (force j d l x) ≤ (n.descFactorial g.length : ℚ) *
      ∑ H ∈ regions k hn hj x, probability (fun B =>
        B ∈ Fintype.piFinset (populationBatch (representative k hn hj x H) (fixedMarks g h))
          ∧ Reentry.Uniform2754.HighSource.suffix k n (force j d l x) j B) := by
  rw [fixedDraw h legal]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  obtain ⟨q,same⟩ := forcedPast k j d l x
  apply bucketUnion _ (regions k hn hj x) (fun H B =>
    B ∈ Fintype.piFinset (populationBatch (representative k hn hj x H) (fixedMarks g h))
      ∧ Reentry.Uniform2754.HighSource.suffix k n (force j d l x) j B)
  · intro B e
    obtain ⟨H,hH,hb⟩ := regionCover k hn hj x B (priorPast q same e.1.1)
    refine ⟨H,hH,Fintype.mem_piFinset.mpr fun i => (takeTicket _ _).mpr ⟨hb i,?_⟩,e.1.2⟩
    intro z hz eq
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hz
    rw [←eq]
    have hit := e.2 a
    rw [Reentry.Uniform2754.HighSource.occupied,pastFrame q] at hit
    exact hit
  exact fun _ _ => le_rfl

/-- If the auxiliary ticket leaves early, the physical near label
cannot supply a child in any of the remaining sibling subtrees. -/
theorem earlyRetired {p : Fin 44} {m : Fin 8} (hi : p.val ≤ 27) (small : m.val < 7)
    (mem : g ∈ filtered k n p.val m.succ) (h : g.length ≤ n)
    (hd : d < generation g) (x : Ticket) (i : Fin g.length)
    (near : g.get i = (generation g, size (generation g)))
    (B : Bucket n)
    (e : fixedRole k (force p.val d (len (generation g) d) x) p.val g (Fin.castLEEmb h) B) :
    Retired k p.val d (force p.val d (len (generation g) d) x) (B (Fin.castLEEmb h i)) := by
  let y := force p.val d (len (generation g) d) x
  have sz : m.succ.val < 8 := by rw [Fin.val_succ]; omega
  have lim := (nearSlot mem sz).2.1
  have hit := e.2 i
  rw [near] at hit
  have w : (firstFrame k y p.val).atSite (generation g)
      ((Event.path k (B (Fin.castLEEmb h i))).site (p.val+1+generation g))
      (↑(1024+2^generation g:ℕ)) := by
    push_cast
    exact hit
  intro u ne l low z child
  exact retiredTree (anchor k y p.val)
    (targetTurn p.val d (len (generation g) d) (by unfold len;omega) (by unfold len;omega) k x)
    w (by omega) hd ne low child

#print axioms earlyRetired
#print axioms forcedRegions
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
