import Uniform2754HighSourceOrbitInnerPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {a w : Path} {s i : ℕ} {d : Fin 4}

theorem zeroAlias (m : markAt a w i 0 1) :
    AliasSite (a.site (i+1)) (w.site (i+1)) := by
  have h : (frame w i).atSite 0 (a.site (i+1)) (1024+1) := m.2.2
  have r := origin w i
  unfold AliasSite
  cases e : (frame w i).reverse <;>
    simp only [FrameOf.atSite,orient,e,Geometry.same,Bool.false_eq_true,↓reduceIte,
      Geometry.size,pow_zero,one_mul] at h r ⊢ <;> omega

theorem zeroDark (m : markAt a w (s+d.val) 0 1)
    (quiet : (event a w (s+d.val+1)).arrival ≠ true) :
    Models a w s .dark := by
  have arrival (u : ℕ) (lo : s ≤ u) (hi : u<s+4) : (event a w u).arrival ≠ true := by
    by_cases k : u ≤ s+d.val
    · rw [priorSilent m (by decide) k (by omega)]
      decide
    obtain ⟨j,rfl⟩ : ∃ j,u=s+d.val+1+j := ⟨u-(s+d.val+1),by omega⟩
    by_cases b : j=0
    · subst j; exact quiet
    intro e
    rw [arrivalEq] at e
    rcases returnUsed m (by decide) e with p|p <;> omega
  refine ⟨trivial,?_⟩
  intro u hu
  change event a w (s+u) = .silent
  induction u with
  | zero => exact priorSilent m (by decide) (by omega) (by omega)
  | succ u ih =>
    have c : (event a w (s+u.succ)).central ≠ true := by
      rw [Nat.add_succ,←eventCarry,ih (by omega)]
      decide
    have b := arrival (s+u.succ) (by omega) (by omega)
    cases h : event a w (s+u.succ) <;> simp [h,Event.central,Event.arrival] at c b ⊢

theorem zeroNotExposed (m : markAt a w (s+d.val) 0 1)
    (quiet : (event a w (s+d.val+1)).arrival ≠ true) :
    ¬exposed a w s d := by
  rintro (e|⟨c,h,j,l,x,g,v⟩)
  · exact e (zeroDark m quiet)
  have r := zeroAlias m
  rw [show s+d.val+1=s+c.val+1+(d.val-c.val) by omega] at r
  rcases returnAlias v l r with t|t
  · exact (ne_of_lt g) t.2
  omega
#print axioms zeroNotExposed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
