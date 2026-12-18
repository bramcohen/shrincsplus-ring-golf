import Uniform2754HighSourceOrbitFirstLatest
import Uniform2754HighSourceOrbitFirstReach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2600
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
variable {j : ℕ} {i : Fin 63} {k : Fin 3} {r : Ticket} {y : ℤ}
    {xs : Demand n}

def reused (xs : Demand n) (y : ℤ) (a : Fin n) :=
  following y (latest xs a).x (latest xs a).i

theorem validCenter (s : xs∈choices n j i k r y) (w : WindowPlan j i) :
    let f := firstFrame k r j
    let v := adjusted j i k r y w
    f.reverse=v.reverse ∧ f.atSite 11 v.site (y+w.offset) := by
  obtain ⟨b,h,rfl⟩ := mem_image.mp s
  obtain ⟨_,_,_,_,m⟩ := (mem_filter.mp h).2.2
  obtain ⟨v,rev,site,_⟩ := m w.offset w.width w.left w.inside w.right
  dsimp only [adjusted]
  rw [sameFrame rev site]
  exact ⟨rev.symm,site⟩

theorem tested (s : xs∈choices n j i k r y) (l : j < 26) (w : WindowPlan j i)
    {H : Family n} (vis : ∀ a, Exposed k (j+1) (H a))
    (a : Fin n) (ha : a∈names xs) (z : Spot) (hz : z∈slotsHere w.width w.depth) :
    rateTest (adjusted j i k r y w) k (j+12) w.width (markedHistory H xs k r j)
      a z (reused xs (y+w.offset) a z) := by
  obtain ⟨rev,site⟩ := validCenter s w
  have h := latestSpec xs ha
  have b := (slotsMem _).mp hz
  have c := w.time
  refine oldRate rev site (earlyMark s h.1) (by omega) (releaseMark s l vis a) ?_
  exact fun x hx => hx.2 _ h.1 h.2.1

def unused (xs : Demand n) := univ \ (names xs).toFinset

theorem plainGate (s : xs∈choices n j i k r y) (l : j < 26) (w : WindowPlan j i)
    {H : Family n} (vis : ∀ a, Exposed k (j+1) (H a))
    {P : Bucket n → Prop}
    (asks : ∀ b,P b → history H b ∧ shape k (Event.path k r) j xs b)
    {o A : ℚ} (ho : 0 ≤ o) (ha : 0 ≤ A)
    (price : ∀ m ≤ (slotsHere w.width w.depth).card,
       orderedCost (unused xs) (fun _ => 1/2048) m ≤ A*o^m)
    (S : Finset Spot) (sub : S ⊆ slotsHere w.width w.depth) :
    gate (adjusted j i k r y w) k (j+12) w.width o (reused xs (y+w.offset)) (names xs) P univ S
      (probability (history (markedHistory H xs k r j))*A) := by
  have nd : (names xs).Nodup := by simp [names,List.nodup_dedup]
  refine gateFromHistory k ho ha (fun _ _ => followNN _ _ _ _) _ _ _ price _ nd univ rfl
    (markedHistory H xs k r j) P ?_ S sub (tested s l w vis) ?_ le_rfl
  · intro b h a
    obtain ⟨u,q⟩ := asks b h
    refine ⟨u a,?_⟩
    intro z hz eq
    subst a
    exact q z hz
  intro a u z hz
  have m : a∉names xs := fun h => (mem_sdiff.mp u).2 (List.mem_toFinset.mpr h)
  have b := (slotsMem _).mp hz
  have c := w.time
  exact freshRate (releaseFresh vis m) (by omega)
#print axioms plainGate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
