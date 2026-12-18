import Uniform2754ChainRepairAnchorSite

/-! Terminal guard coverage at cut 44, adapted from Almog’s CH23 draft a7c8011c.
This constructs the anchor corresponding to on36 and on40. A landing price
is a separate obligation. The coverage proof does not assume a minimum load. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial
open scoped Classical
noncomputable section

namespace Coins.FortyFour
variable {n : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n} {T : Finset (Fin n)}

/-- Keep the image, not four distinct names: a contributor can supply several slots. -/
def pinned44 (k : Fin 3) (x : Ticket) (b : Bucket n) (T : Finset (Fin n)) :=
  ∃ f : Fin 4 → Fin n, (∀ d, Masks.supplies (Event.terminal k (b (f d)))
    (Event.terminal k x) d) ∧ T = univ.image f

theorem anchor (h : Event.regular k b x) :
    ∃ T : Finset (Fin n), T.Nonempty ∧ pinned44 k x b T := by
  have get (d : Fin 4) : ∃ i, Masks.supplies (Event.terminal k (b i)) (Event.terminal k x) d :=
    (Masks.splitGuard _ _).mp h.2 d
  choose f good using get
  exact ⟨univ.image f, ⟨f 0, mem_image_of_mem _ (mem_univ _)⟩, f, good, rfl⟩

theorem captured (h : pinned44 k x b T) (i : Fin n) (m : i ∈ T) :
    visible 44 (Event.path k x) (Event.path k (b i)) := by
  obtain ⟨f, good, rfl⟩ := h
  obtain ⟨d, _, rfl⟩ := mem_image.mp m
  exact byProbe (by decide) (q := .last d) trivial (good d)

def on44 (n : ℕ) (k : Fin 3) : Anchor n k 44 :=
  ⟨pinned44 k, fun _ _ h => anchor h, fun _ _ _ h => captured h⟩

theorem guardTeam (h : pinned44 k x b T) :
    T.card ≤ 4 ∧
    Guard (fun i : ↥T => Event.terminal k (b i.val)) (Event.terminal k x) ∧
    ∀ i ∈ T, Affects (Event.terminal k (b i)) (Event.terminal k x) := by
  obtain ⟨f, good, rfl⟩ := h
  refine ⟨card_image_le.trans (by simp), (Masks.splitGuard _ _).mpr ?_, ?_⟩
  · exact fun d => ⟨⟨f d, mem_image_of_mem _ (mem_univ _)⟩, good d⟩
  intro i hi
  obtain ⟨d, _, rfl⟩ := mem_image.mp hi
  exact Masks.suppliesAffects (good d)

open PhysicalRanks
variable {a w : Contacts.Path} {c u : PhysicalRanks.Column}

/-- A noncentral guard contributor was silent throughout both ordinary words.
This does not exclude an earlier role before the window starting at 36. -/
theorem noncentral (h : Affects (realize (a.site 44) c) (realize (w.site 44) u))
    (ne : a.site 44 ≠ w.site 44) :
    a.site 44 ∈ PhysicalRanks.regions (w.site 44) ∧ Models8 a w .dark :=
  ⟨PhysicalRanks.loc ne (touchSupport (affectsTouch h)), allQuiet h ne⟩

/-- In particular, even an outer marker at 45, after the first guard bit,
cannot serve the guard. The completed paths retain that bit. -/
theorem noOuter (h : Affects (realize (a.site 44) c) (realize (w.site 44) u))
    (i : Fin 8) : ¬ outerAt (completePath a c) (completePath w u) 36 i.val :=
  fun m => allFree m i.isLt h

#print axioms on44
#print axioms guardTeam
#print axioms noncentral
#print axioms noOuter
end Coins.FortyFour
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
