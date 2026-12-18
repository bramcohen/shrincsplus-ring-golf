import Uniform2754HighSourceDeparture
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable (k : Fin 3) (x : Ticket) (i : ℕ)

theorem trackKeep (m : Mode i) {y z : Ticket}
    (o : Event.owner k z=Event.owner k y) (rank : Event.digits z=Event.digits y)
    (sites : ∀ u ≤ time m, (Event.path k z).site u=(Event.path k y).site u)
    (q : track k x i m y) : track k x i m z := by
  rcases m with _|(_|⟨j,b⟩)
  · rw [track,o];exact q
  · change follows k x z (i+1) ∧ Event.digits z i < Event.digits x i
    rw [rank]
    exact ⟨fun u h => (sites u h).trans (q.1 u h),q.2⟩
  rw [track,sites (j.val+1) le_rfl]
  exact ⟨fun u h => (sites u (Nat.le_succ_of_le h)).trans (q.1 u h),q.2⟩

theorem timeBound (m : Mode i) : time m ≤ i+1 := by
  rcases m with _|(_|⟨j,b⟩) <;> simp [time]

theorem trackOpen (hi : i<44) (m : Mode i) : Exposed k (i+1) (track k x i m) := by
  intro a h n y b e
  refine trackKeep k x i m ?_ ?_ ?_ e
  · exact Fin.ext (congrArg (fun z : Fin 64 => z.val % Event.width k) (Wide.owner y a b))
  · unfold Event.digits
    rw [Wide.ranks]
  intro u v
  have t := timeBound i m
  exact Wide.start k y a b (by omega) (by omega)

theorem trackStable (hi : i<44) (m : Mode i) {t : ℕ} (lo : i+1≤t) :
    stableUntil k (time m) t (track k x i m) := by
  intro y b q
  refine trackKeep k x i m ?_ ?_ ?_ q
  · change (draw k (Window.rewriteBits k (t-min 11 (t-time m)) y b)).1.1=(draw k y).1.1
    rw [Window.rewriteBits,Equiv.apply_symm_apply]
    rfl
  · have a : (draw k (Window.rewriteBits k (t-min 11 (t-time m)) y b)).2.1 = (draw k y).2.1 := by
      rw [Window.rewriteBits,Equiv.apply_symm_apply]
    exact congrArg Paths.ordinary a
  intro u v
  have w := timeBound i m
  rw [←drawSite k _ _ (by omega : u≤44),Window.rewriteBits,Equiv.apply_symm_apply,
    Window.patchStart k _ _ _ _ (by omega),drawSite k _ _ (by omega : u≤44)]

theorem trackValid (m : Mode i) (u : m≠none) (c : m≠some none) :
    1≤time m ∧ time m ≤ i ∧ -4≤gap m ∧ gap m≤4 := by
  rcases m with _|(_|⟨j,b⟩)
  · contradiction
  · contradiction
  cases b <;> simp [time,gap] <;> omega

theorem trackSite (m : Mode i) (u : m≠none) (c : m≠some none) (y : Ticket)
    (q : track k x i m y) :
    (releaseFrame (Event.path k x) i (time m)).atSite 0 ((Event.path k y).site (time m)) (gap m) := by
  rcases m with _|(_|⟨j,b⟩)
  · contradiction
  · contradiction
  cases b <;> exact q.2
#print axioms trackStable
#print axioms trackOpen
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
