import HeavyHeadEight2752
import Uniform2752InteriorBandLevelCost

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

structure Scale (d : Small.Lists X) (m c : ℕ) (r u : ℚ) : Prop where
  premium : 0 ≤ u
  live : d.G.card = 0 → d.k = 0
  bound : d.scale ≤ Model.falling r 2048 (m+d.k) * u / ↑(∏ j ∈ range d.k, (c-8*j))

theorem numeric {d : Small.Lists X} {m c : ℕ} {r u : ℚ} (s : Scale d m c r u)
    (N : ℕ) (up : r ≤ N) (i l : ℕ) (hl : l ≤ d.k) :
    (Nat.choose (i+l) i : ℚ) * d.price l / 26^(i+l) ≤
      u / 26^i * Small.levelValue N m d.k d.G.card c i l := by
  rw [← Contacts.Sieve.level_eq N m d.k d.G.card c i l u hl s.live]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold Small.Lists.price
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact s.bound.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Small.fall_le up _) s.premium) (Nat.cast_nonneg _))

namespace Family
variable {B f} {D : Finset X} {R : ℚ} (t : B.Family f R a E D)

structure Grid (t : B.Family f R a E D) where
  ceiling : ℕ
  up : R ≤ ceiling
  bound : ℕ
  demand : Finset Arc → ℕ
  premium : Finset Arc → ℚ
  rates : View.Rates
  scale : ∀ S ∈ t.menu.sets, Scale (t.group S) S.card (demand S) R (premium S)
  donors : ∀ S ∈ t.menu.sets, t.menu.count S ≤ bound
  nn : ∀ h ≤ 7, ∀ i ≤ bound, ∀ L ∈ (t.menu.picks i).image restOf, ∀ g, 0 ≤ rates h i L g
  pay : ∀ i ≤ bound, ∀ p ∈ t.menu.picks i, ∀ l ≤ (t.group p.1).k,
    premium p.1 / 26^i * Small.levelValue ceiling p.1.card (t.group p.1).k
      (t.group p.1).G.card (demand p.1) i l ≤
      rates (min 7 (i+l)) i (restOf p) (Large.code p).1
  cap : ∀ h ≤ 7, ∑ i ∈ range (bound+1), View.eraseBill t.menu (rates h i) ≤ B.principal.H

def Grid.eight {t : B.Family f R a E D} (g : t.Grid) : t.Eight where
  bound := g.bound
  rates := g.rates
  donors := g.donors
  nn := g.nn
  cap := g.cap
  pay i hi p hp l hl :=
    (numeric (g.scale _ (t.menu.valid hp).1) g.ceiling g.up i l hl).trans (g.pay i hi p hp l hl)
end Family

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.numeric
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
