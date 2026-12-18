import Uniform2754HighSourceOrbitFirstFamily
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2600
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
variable {k : Fin 3} {H : Family n} {a : Fin n} {z : Spot}
theorem exposedRate {u : ℕ} (vis : Exposed k u (H a)) (lo : u ≤ t+z.1) (hi : t+z.1 ≤ 46) :
    rateTest f k t g H a z (1 / (2:ℚ)^(min 11 (t+z.1-u))) := by
  by_cases hit : ∃ x,H a x ∧ matched f k t g z x
  · obtain ⟨x,_,v⟩ := hit
    refine le_trans ?_ (pointAfter vis lo hi ((Event.path k x).site (t+z.1)))
    apply probMono
    intro y h
    exact ⟨h.1,FrameOf.siteUnique (show f.atSite z.1 _ _ from h.2.2.2) v.2.2⟩
  unfold rateTest
  have none := not_exists.mp hit
  have zero : probability (fun x => H a x ∧ matched f k t g z x) = 0 := by
    simp [probability,avg,Masks.ind,none]
  rw [zero]
  exact mul_nonneg (probNN _) (by positivity)

theorem freshRate (vis : Exposed k t (H a)) (hi : t+11+z.1 ≤ 46) :
    rateTest f k (t+11) g H a z (1 / 2048) := by
  have u := exposedRate (f:=f) (t:=t+11) (z:=z) (g:=g) vis (by omega) hi
  rw [min_eq_left (by omega)] at u
  norm_num at u
  exact u

def canFollow (y x : ℤ) (j : ℕ) (z : Spot) :=
  Geometry.reaches (1024+x) (11+z.1-j) (size z.1*y+(1024+z.2))

def following (y x : ℤ) (j : ℕ) (z : Spot) : ℚ :=
  if canFollow y x j z then 1 / (2:ℚ)^(min 11 (11+z.1-j)) else 0

theorem followNN (y x : ℤ) (j : ℕ) (z : Spot) : 0 ≤ following y x j z := by
  unfold following
  split <;> positivity

theorem geometry {v : FrameOf} {x y : ℤ} {j : ℕ} {r : Ticket}
    (rev : f.reverse=v.reverse) (site : f.atSite 11 v.site y) (hj : j < 11)
    (first : f.atSite j ((Event.path k r).site (t+j)) (1024+x))
    (last : matched v k (t+11) g z r) : canFollow y x j z := by
  let w := Event.path k r
  have u := FrameOf.reachFrom first
    (orientReach f.reverse f.site.val j (tapeReach w.site w.dir w.follows (t+j) (11+z.1-j)))
  rw [show t+j+(11+z.1-j)=t+11+z.1 by omega,
      show j+(11+z.1-j)=11+z.1 by omega] at u
  obtain ⟨b,lo,hi,c⟩ := u
  have endSite := combineFrames rev site
    (show v.atSite z.1 (w.site (t+11+z.1)) (1024+z.2) from last.2.2)
  exact ⟨b,lo,hi,Eq.trans c endSite⟩

theorem oldRate {v : FrameOf} {x y : ℤ} {j : ℕ} (rev : f.reverse=v.reverse)
    (site : f.atSite 11 v.site y) (hj : j < 11) (hi : t+11+z.1 ≤ 46)
    (vis : Exposed k (t+j) (H a))
    (first : ∀ r,H a r → f.atSite j ((Event.path k r).site (t+j)) (1024+x)) :
    rateTest v k (t+11) g H a z (following y x j z) := by
  unfold following
  split
  · have u := exposedRate (f:=v) (t:=t+11) (z:=z) (g:=g) vis (by omega) hi
    rw [show t+11+z.1-(t+j)=11+z.1-j by omega] at u
    exact u
  rename_i impossible
  have none (r : Ticket) : ¬ (H a r ∧ matched v k (t+11) g z r) :=
    fun m => impossible (geometry rev site hj (first r m.1) m.2)
  unfold rateTest
  rw [mul_zero]
  have zero : probability (fun x => H a x ∧ matched v k (t+11) g z x) = 0 := by
    simp [probability,avg,Masks.ind,none]
  exact zero.le
#print axioms freshRate
#print axioms oldRate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
