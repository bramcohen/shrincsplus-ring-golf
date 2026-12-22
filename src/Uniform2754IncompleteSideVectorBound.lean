import Uniform2754IncompleteSideMirror
import Uniform2754IncompleteSideVectorRead
import Uniform2754IncompleteSideBridge
import Uniform2754IncompleteSideEnvelope

namespace Uniform2754.SideEval.Wide.Lane
open Finset

theorem incomingVector {p : Lane} (ok : p.Valid) (pass : (p.row 0).2.2 = true)
    {α : Type} (S : Finset α) (b : α → ℕ) {r a : ℕ}
    (hr : r < p.stop) (ha : p.floorAt r ≤ a) (inj : Set.InjOn b S)
    (legal : ∀ z ∈ S, r < b z ∧ b z ≤ p.stop ∧ a ≤ start (b z) ∧ start (b z) ≤ r+p.gap) :
    ∑ z ∈ S, p.output r (b z) ≤ digit p.w (p.index r) (p.vector r a) := by
  have le := listDom (p.output r) (S.image b).toList
  rw [Finset.toList_toFinset,sum_image inj] at le
  refine le.trans (vectorCover ok pass hr a ha _ (Finset.nodup_toList _) ?_)
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_toList.mp hi)
  exact legal z hz

end Uniform2754.SideEval.Wide.Lane

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
open _root_.Uniform2754.SideEval.Wide

structure Endpoints (D : Cover.Band Spot) (stop : ℕ) (addr : Spot → ℕ) : Prop where
  aligned : ∀ z ∈ slotsHere 1 11, D.right z ≤ stop →
    (_root_.Uniform2754.SideEval.start (addr z) : ℤ) = D.left z ∧ (addr z : ℤ) = D.right z
  unique : ∀ u ∈ slotsHere 1 11, D.right u ≤ stop →
    ∀ v ∈ slotsHere 1 11, D.right v ≤ stop → addr u = addr v → u = v

theorem leftEnds {stop : ℕ} (small : stop < 2048) : Endpoints intervals stop endId := by
  constructor
  · intro z hz lim
    exact (indexTile z hz (by omega)).2
  intro u hu su v hv sv e
  exact uniqueEnd hu hv (by omega) (by omega) e

theorem rightEnds {stop : ℕ} (small : stop < 2048) :
    Endpoints (intervals.flip 2048) stop (fun z => endId (reflectSpot z)) := by
  have eq (z) (hz : z ∈ slotsHere 1 11) :
      intervals.right (reflectSpot z) = (intervals.flip 2048).right z :=
    reflectedRight z ((slotsMem z).mp hz).1
  constructor
  · intro z hz lim
    have a := (leftEnds small).aligned _ (reflectedMem hz) ((eq z hz).trans_le lim)
    rw [eq z hz,reflectedLeft z ((slotsMem z).mp hz).1] at a
    exact a
  intro u hu su v hv sv e
  have same := (leftEnds small).unique _ (reflectedMem hu) ((eq u hu).trans_le su)
    _ (reflectedMem hv) ((eq v hv).trans_le sv) e
  simpa only [reflect_twice] using congrArg reflectSpot same

variable {D : Cover.Band Spot} {addr : Spot → ℕ} {p : Lane}

def component (p : Lane) (r a : ℕ) := digit p.w (p.index r) (p.vector r a)

theorem componentBound (ok : p.Valid) (pass : (p.row 0).2.2 = true)
    (ends : Endpoints D p.stop addr) {r a : ℕ} (hr : r < p.stop) (ha : p.floorAt r ≤ a) :
    (∑ z ∈ (outgoing D (slotsHere 1 11) p.gap p.stop r).filter (fun z => (a:ℤ) ≤ D.left z),
      p.output r (addr z)) ≤ component p r a := by
  refine Lane.incomingVector ok pass _ _ hr ha ?_ ?_
  · intro u hu v hv e
    obtain ⟨mu,⟨⟨_,su⟩,_⟩⟩ := mem_filter.mp (mem_filter.mp hu).1
    obtain ⟨mv,⟨⟨_,sv⟩,_⟩⟩ := mem_filter.mp (mem_filter.mp hv).1
    exact ends.unique u mu su v mv sv e
  intro z hz
  obtain ⟨live,first⟩ := mem_filter.mp hz
  obtain ⟨mem,⟨⟨_,last⟩,reach,adv⟩⟩ := mem_filter.mp live
  change D.left z ≤ (r:ℤ)+p.gap at reach
  change (r:ℤ) < D.right z at adv
  change D.right z ≤ (p.stop:ℤ) at last
  obtain ⟨l,t⟩ := ends.aligned z mem last
  omega

#print axioms componentBound
#print axioms rightEnds
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
open _root_.Uniform2754.SideEval.Wide

variable {ι α : Type}

structure Projection (ι α : Type) (gap stop : ℕ) where
  keys : Finset ι
  lane : ι → Lane
  weight : ι → α → ℚ
  valid : ∀ i ∈ keys, (lane i).Valid
  checked : ∀ i ∈ keys, ((lane i).row 0).2.2 = true
  gaps : ∀ i ∈ keys, (lane i).gap = gap
  stops : ∀ i ∈ keys, (lane i).stop = stop
  nn : ∀ i ∈ keys, ∀ s, 0 ≤ weight i s

namespace Projection
variable {gap stop : ℕ} (P : Projection ι α gap stop)
  {D : Cover.Band Spot} {addr : Spot → ℕ} {last : α → ℚ}

def value (r a : ℕ) (s : α) :=
  ∑ i ∈ P.keys, (component (P.lane i) r a : ℚ) * P.weight i s

def edge (addr : Spot → ℕ) (r : ℤ) (z : Spot) (s : α) :=
  ∑ i ∈ P.keys, ((P.lane i).output r.toNat (addr z) : ℚ) * P.weight i s

def Terminal (last : α → ℚ) :=
  ∀ s, last s ≤ ∑ i ∈ P.keys, ((P.lane i).scale : ℚ) * P.weight i s

theorem valueBound (ends : Endpoints D stop addr) (term : P.Terminal last)
    {r a : ℕ} (hr : r ≤ stop) (ha : ∀ i ∈ P.keys, (P.lane i).floorAt r ≤ a) :
    priceAtState D (slotsHere 1 11) gap stop last (P.edge addr) r a ≤ P.value r a := by
  intro s
  unfold priceAtState value
  by_cases h : r = stop
  · subst r
    rw [if_pos rfl]
    refine (term s).trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ?_) (P.nn i hi s))
    have seed := Lane.vectorSeed (P.valid i hi) (P.checked i hi) a (by
      rw [P.stops i hi]
      exact ha i hi)
    rw [P.stops i hi] at seed
    exact seed
  rw [if_neg (by omega)]
  unfold edge
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_mul,← Nat.cast_sum,Int.toNat_natCast]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (P.nn i hi s)
  have le := componentBound (D := D) (addr := addr) (r := r) (P.valid i hi) (P.checked i hi)
    (by rw [P.stops i hi]; exact ends) (by rw [P.stops i hi]; omega) (ha i hi)
  rw [P.gaps i hi,P.stops i hi] at le
  exact le

theorem table (ends : Endpoints D stop addr) (term : P.Terminal last)
    (nn : ∀ s, 0 ≤ last s) {K : Spot → (α → ℚ) → α → ℚ}
    (mono : ∀ z, Monotone (K z))
    (localPrice : ∀ r : ℕ, r < stop → ∀ z ∈ outgoing D (slotsHere 1 11) gap stop r,
      K z (P.value (addr z) (r+gap+1)) ≤ P.edge addr r z) :
    StateTable D (slotsHere 1 11) gap stop K last (P.edge addr) := by
  refine ⟨nn,?_,?_⟩
  · intro r _ _ z _ s
    exact sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (P.nn i hi s)
  intro r lo hi z hz s
  lift r to ℕ using lo
  obtain ⟨mem,⟨⟨_,cap⟩,reach,_⟩⟩ := mem_filter.mp hz
  change D.right z ≤ (stop:ℤ) at cap
  change D.left z ≤ (r:ℤ)+gap at reach
  obtain ⟨l,t⟩ := ends.aligned z mem cap
  refine le_trans (mono z ?_ s) (localPrice r (by omega) z hz s)
  rw [←t,show (r:ℤ)+gap+1 = ((r+gap+1:ℕ):ℤ) by omega]
  refine P.valueBound ends term (by omega) ?_
  intro i hi
  apply Lane.lowerQuery
  unfold Lane.Request
  rw [P.gaps i hi]
  omega

#print axioms table
end Projection
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
