import HeavyNearRows2752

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

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

open GuardPower.Exchange PhysicalRanks
variable (s : Source q) (l : Timeline) (c : List Arc → ℕ)
  (N : Fin 5) (d : Fin N.val → ↥shifts) (x : Core k)
  (S : Finset (Fin q)) (v : Data)
variable (hj : j < 36) (L : Finset (Index k l N q)) (G : ℚ)

def basic (m : Option (Fin 6)) (u : Index k l N q) := normalCase k j l N x hj u m
def waived (z : Fin 11) (b : Fin 4) (w : FreeKey) (u : Index k l N q) :=
  freeCase k j l N x hj u z b w
def required (z : Fin 11) (b : Fin 4) (m : Fin 6) (u : Index k l N q) :=
  forceCase k j l N x hj u z b m

def Regular (a : Setting) (C : Index k l N q → Prop) (F : ℚ) :=
  Columns k j s l c N d x S v empty a (L.filter C) F (fun _ h => h.forced = fun _ => ∅)

def Required (z : Fin 11) (b : Fin 4) (m : Fin 6) (F : ℚ) :=
  Columns k j s l c N d x S v (atOne z (some b)) (atOne z none)
    (L.filter (required k j l N x hj z b m)) F
    (fun u h => ∃ i, Named u.val.2.2 m.val i ∧ h.forced = singletonAt i z)

structure Costs : Prop where
  base : ∀ m, Regular k j s l c N d x S v L empty (basic k j l N x hj m)
    (baseRate v (take j hj x.2) m * G)
  free : ∀ z b w, Regular k j s l c N d x S v L (atOne z (some b)) (waived k j l N x hj z b w)
    (freeRate j v (take j hj x.2) (time z b) w * G)
  force : ∀ z b m, Required k j s l c N d x S v hj L z b m
    (forcedRate j v (take j hj x.2) (time z b) m * G)

variable (live : ∀ u ∈ L, 0 < priceAt s k j l c N d x S u)
include live in
theorem regular_group (a : Setting) (C : Index k l N q → Prop) (F : ℚ) (nn : 0 ≤ F)
    (cols : Regular k j s l c N d x S v L a C F) :
    GroupBound v k j l empty a (portion L (priceAt s k j l c N d x S) C) F := by
  refine from_columns k j s l c N d x S v empty a _ F _ nn ?_ cols
  exact fun u => normal_reference s k j l c N d x u.val S (live _ (mem_filter.mp u.property).1)

include live in
theorem required_group (z : Fin 11) (b : Fin 4) (m : Fin 6) (F : ℚ) (nn : 0 ≤ F)
    (cols : Required k j s l c N d x S v hj L z b m F) :
    GroupBound v k j l (atOne z (some b)) (atOne z none)
      (portion L (priceAt s k j l c N d x S) (required k j l N x hj z b m)) F := by
  refine from_columns k j s l c N d x S v _ _ _ F _ nn ?_ cols
  intro u
  obtain ⟨hu,_,zero,dt,i,hi,yes⟩ := mem_filter.mp u.property
  have pos := live u.val hu
  have loc := stored k j l N x u.val i s c d S pos hj m zero hi
  rw [show j+1+m.val = time z b by omega] at loc
  obtain ⟨h,hr,hf⟩ := forced_ref k j l N x u.val i z b s c d S pos loc yes
  exact ⟨h,hr,i,hi,hf⟩
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.regular_group
#print axioms MarkerTerms.NearArc.required_group
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
