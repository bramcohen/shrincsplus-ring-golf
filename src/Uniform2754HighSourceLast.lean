import Uniform2754HighSourceFrontTime
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

def alternate (y : Site) (b : Bool) : Site := ⟨(y.val+1024+b.toNat)%2049,by omega⟩
theorem eitherParent {x y : Site} {b : Bool} (p : Pair x (step y b)) :
    x=y ∨ x=alternate y b := by
  obtain ⟨c,q⟩ : ∃ c, step x c=step y b := by
    rcases p with e|e
    · exact ⟨false,e.symm⟩
    exact ⟨true,e.symm⟩
  by_cases z : c=b
  · subst c
    have u := childInjective (eqChild _ _ _ _ q)
    left
    apply Fin.ext
    unfold Geometry.same at u
    omega
  right
  have u : Geometry.same x.val (y.val+(1024:ℤ)+b.toNat) := by
    apply (otherParent (bitNat b)).mp
    rw [show 1-(b.toNat:ℤ) = c.toNat by cases c <;> cases b <;> simp_all]
    exact eqChild _ _ _ _ q
  apply Fin.ext
  unfold Geometry.same at u
  unfold alternate
  dsimp
  omega

variable (k : Fin 3) {n : ℕ} (x : Ticket)

def lastPair (b : Bucket n) :=
  ∀ c, ∃ a, Pair ((Event.path k (b a)).site 45) (step (Event.terminal k x).mid c)

theorem lastPairOfGuard (b : Bucket n) (e : Guard (Event.terminal k ∘ b) (Event.terminal k x)) :
    lastPair k x b := by
  obtain ⟨⟨u,p⟩,⟨v,q⟩,_⟩ := e
  have mid (y : Ticket) : (Event.path k y).site 45=(Event.terminal k y).mid :=
    (Event.path k y).follows 44
  intro c
  by_cases d : c=(Event.terminal k x).v
  · refine ⟨v,?_⟩
    rw [mid,d]
    rcases q with ⟨w,_⟩|⟨w,_⟩
    · simp only [End.leaf,End.sib,Function.comp_apply] at w <;> rw [←w] <;> exact pairStep _ _
    simp only [End.leaf,End.sib,Function.comp_apply] at w <;> rw [←w] <;> exact pairStep _ _
  refine ⟨u,?_⟩
  rw [mid,show c= !(Event.terminal k x).v by cases c <;> cases z : (Event.terminal k x).v <;> simp_all]
  rcases p with w|⟨w,_⟩
  · simp only [End.leaf,End.sib,Function.comp_apply] at w <;> rw [←w] <;> exact pairStep _ _
  simp only [End.leaf,End.sib,Function.comp_apply] at w <;> rw [←w] <;> exact pairStep _ _
#print axioms lastPairOfGuard
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
