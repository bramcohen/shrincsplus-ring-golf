import Uniform2754HighSourceOrderedEventOrdForestCoord

/-! Position along the directed daily walk, relative to the hidden
path. The same coordinate identifies the root and both children. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

abbrev Position := Forest.Off

def pos (path : ℕ → Site) (t : ℕ) (x : Site) : Position :=
  -2 * ForestMass.off path t x

def rootPos (bit : ℕ → Bool) (t : ℕ) : Position :=
  4 * ((bit (t-1)).toNat : Position) - 2

def nextPos (bit : ℕ → Bool) (t : ℕ) (x : Position) (b : Bool) : Position :=
  2 * (x + (bit t).toNat - b.toNat)

variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ t, path (t+1) = step (path t) (bit t))

theorem off_pos (t : ℕ) (x : Site) : 1024 * pos path t x = ForestMass.off path t x := by
  rw [pos,← mul_assoc,show (1024 : Position) * -2 = 1 by decide,one_mul]

theorem pos_bijective (t : ℕ) : Function.Bijective (pos path t) := by
  constructor
  · intro x y h
    apply off_inj path t
    rw [← off_pos,← off_pos path t y,h]
  intro z
  obtain ⟨x,hx⟩ := off_surj path t (1024*z)
  exact ⟨x,by rw [pos,hx,← mul_assoc,show (-2 : Position)*1024 = 1 by decide,one_mul]⟩

theorem pos_self (t : ℕ) : pos path t (path t) = 0 := by simp [pos,ForestMass.off]

theorem pos_shift (t : ℕ) (x : Site) : pos path t (sh x) = pos path t x + 1 := by
  have h : ForestMass.off path t (sh x) = ForestMass.off path t x + 1024 := by
    unfold ForestMass.off
    rw [sh_zc]
    ring
  rw [pos,h,mul_add,show (-2 : Position) * 1024 = 1 by decide,pos]

include hp in
theorem pos_step (t : ℕ) (x : Site) (b : Bool) :
    pos path (t+1) (step x b) = nextPos bit t (pos path t x) b := by
  rw [pos,off_step path bit hp,Forest.kidsd,nextPos,pos]
  ring

include hp in
theorem pos_root {t : ℕ} (ht : 1 ≤ t) (hu : t ≤ 45) (x : Site) :
    x ∈ fullRoots path bit t ↔ pos path t x = rootPos bit t := by
  have hr : pos path t (rt path bit (t-1)) = rootPos bit t := by
    rw [pos,off_rt path bit hp ht,rootPos,Forest.eps]
    cases bit (t-1) <;> decide
  rw [fullRoots,if_pos ⟨ht,hu⟩,mem_singleton,← hr,(pos_bijective path t).1.eq_iff]

#print axioms pos_root
#print axioms pos_shift
#print axioms pos_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
