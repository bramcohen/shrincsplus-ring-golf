import HeavyHeadLevels2752
import HeavyHeadJoint2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.RootElim
variable (B : Book X)

open Contacts.Sieve Contacts.Sieve.Large.Direct.Late
variable (f : View) {x : X → Arc} {a : X → ℚ} {E : Finset X}

namespace Family
variable {B f} {D : Finset X} {R : ℚ} (t : B.Family f R a E D)
structure Eight (t : B.Family f R a E D) where
  bound : ℕ
  rates : View.Rates
  donors : ∀ S ∈ t.menu.sets, t.menu.count S ≤ bound
  nn : ∀ h ≤ 7, ∀ i ≤ bound, ∀ L ∈ (t.menu.picks i).image restOf, ∀ g, 0 ≤ rates h i L g
  pay : ∀ i ≤ bound, ∀ p ∈ t.menu.picks i, ∀ l ≤ (t.group p.1).k,
    (Nat.choose (i+l) i : ℚ) * (t.group p.1).price l / 26^(i+l) ≤
      rates (min 7 (i+l)) i (restOf p) (Large.code p).1
  cap : ∀ h ≤ 7, ∑ i ∈ range (bound+1), View.eraseBill t.menu (rates h i) ≤ B.principal.H

namespace Eight
variable {t} (c : t.Eight)

theorem valid (c : t.Eight) {i : ℕ} {p : Large.Pick i} (hp : p ∈ t.menu.picks i) :
    i ≤ c.bound := by
  by_contra! gt
  rw [Contacts.Sieve.Family.no_picks t.menu c.donors gt] at hp
  exact notMem_empty p hp

theorem nonneg (h : ℕ) (hh : h ≤ 7) (i : ℕ) (L : Finset Arc)
    (hl : L ∈ (t.menu.picks i).image restOf) : ∀ g, 0 ≤ c.rates h i L g := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
  exact c.nn h hh i (c.valid hp) _ (mem_image_of_mem _ hp)

theorem maxima (i l : ℕ) :
    View.Maxima t.menu (fun S => (t.group S).price l) (View.level c.rates i l) := by
  have nn (L : Finset Arc) (hl : L ∈ (t.menu.picks i).image restOf) (g : Fin i → Fin 3) :
      0 ≤ View.level c.rates i l L g :=
    div_nonneg (mul_nonneg (c.nonneg _ (min_le_left _ _) i L hl g) (by positivity))
      (Nat.cast_nonneg _)
  refine ⟨nn,?_⟩
  intro p hp
  by_cases hz : l ≤ (t.group p.1).k
  · have le := c.pay i (c.valid hp) p hp l hz
    have cp : 0 < (Nat.choose (i+l) i : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : i ≤ i+l)
    rw [div_le_iff₀ (by positivity),mul_comm (Nat.choose (i+l) i : ℚ)] at le
    exact (le_div_iff₀ cp).mpr le
  have zero : (t.group p.1).price l = 0 := by
    simp [Small.Lists.price,Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hz)]
  rw [zero]
  exact nn _ (mem_image_of_mem _ hp) _

def certificate (c : t.Eight) : t.Certificate where
  F := View.level c.rates
  maxima := c.maxima
  budget n _ := View.rows t.menu c.rates c.bound B.principal.H c.donors c.nonneg c.cap n

theorem heads (c : t.Eight) (ha : ∀ i, 1 ≤ a i) (h : B.Images f false x a E)
    {N : X → ℕ} {p : X → ℚ} (num : B.Numbered N) (cap : B.Quoted p R) :
    jointHeads B.principal (clipped p N)
      (fun y => B.headInterior f false y + B.headDirect f false y) :=
  c.certificate.heads ha h num cap
end Eight
end Family

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Family.Eight.valid
#print axioms MarkerTerms.Menus.Book.Family.Eight.nonneg
#print axioms MarkerTerms.Menus.Book.Family.Eight.maxima
#print axioms MarkerTerms.Menus.Book.Family.Eight.heads
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
