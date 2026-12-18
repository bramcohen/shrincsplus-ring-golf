import Uniform2754ChainOrderedProofPrefix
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

structure Clock (xs : List (Cover.Mark (Fin n))) where
  near : Cover.Mark (Fin n)
  mem : near ∈ xs
  depth : Fin n → ℕ
  cap : ∀ z ∈ xs, z.i ≤ depth z.key
  endDepth : depth near.key = near.i

def Clock.start (c : Clock xs) (a : Fin n) := c.depth a + if a=c.near.key then 1 else 0

def issued (c : Clock xs) (B : Bool) (a : Fin n) (y : Ticket) :=
  marked v xs a y ∧ (a=c.near.key → Event.turn y (j+1+c.near.i)=B)

theorem issuedFree (c : Clock xs) (B : Bool) (e : realization k x j h b xs) (last : j+h ≤ 45)
    (a : Fin n) : Exposed k (j+1+c.start a) (issued v c B a) := by
  have p := markedFree v e (by omega) a (c.depth a)
    (fun z hz q => q ▸ c.cap z hz)
  intro s hs l y z u
  refine ⟨p s (by unfold Clock.start at hs;omega) _ _ _ u.1,?_⟩
  intro m
  have ai : c.near.i < h := (Cover.Band.Trail.after _ e _ c.mem).1.1
  rw [Clock.start,if_pos m,m,c.endDepth] at hs
  rw [Wide.before _ _ _ (by omega) (by omega)]
  exact u.2 m

theorem issuedHalf (c : Clock xs) (B : Bool) (e : realization k x j h b xs) (last : j+h ≤ 45) :
    probability (Reentry.Uniform2754.HighSource.history (issued v c B)) ≤
    probability (Reentry.Uniform2754.HighSource.history (marked v xs)) * (1/2) := by
  let a := c.near.key
  let P := fun (_ : Fin n) y => Event.turn y (j+1+c.near.i)=B
  let H := marked v xs
  have hit : probability (fun y => H a y ∧ P a y) ≤ probability (H a) * (1/2) := by
    by_cases ex : ∃ y, H a y
    · obtain ⟨y,q⟩ := ex
      have u : c.near.i < h := (Cover.Band.Trail.after _ e _ c.mem).1.1
      have s := markedFree v e (by omega) a c.near.i
        (fun z hz m => (c.cap z hz).trans_eq (by rw [m];exact c.endDepth))
      refine bitAfter s (by omega) ((Event.path k y).site (j+1+c.near.i)) ?_ B
      intro z hz
      have eye := hz.2 c.near c.mem rfl
      have eye' := q.2 c.near c.mem rfl
      unfold matchesAt at eye eye'
      exact FrameOf.siteUnique eye eye'
    simp [probability,not_exists.mp ex,Masks.ind,avgConst]
  have y := historyHit {a} {a} (Subset.refl _) H P (fun _ => 1/2)
    (fun i hi => (mem_singleton.mp hi).symm ▸ hit)
  rw [prod_singleton] at y
  apply le_trans _ y
  apply probMono
  intro X u
  refine ⟨fun i => (u i).1,?_⟩
  intro i hi
  have add (Q : Fin n → Ticket → Prop) (v : Q i (X i)) : i ∈ liveSet {a} Q X :=
    mem_filter.mpr ⟨hi,v⟩
  exact add P ((u i).2 (mem_singleton.mp hi))
#print axioms issuedHalf
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
