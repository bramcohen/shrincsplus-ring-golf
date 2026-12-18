import Uniform2754HighSourceCanonical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
def selectedSize (i h : ℕ) (hh : h≤11) (m : ℕ) : Occurrence :=
  fun k n b x => whole i h k n b x ∧ (selected k n i h hh x b).length=m

theorem canonicalSize (hi : i<44) {h : ℕ} (hh : h≤11) (last : i+h≤44)
    (m : ℕ) (short : m≤11) :
    occurrenceCost (selectedSize i h hh m) k n ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ widthRoutes k i h m, roleQuote k y i n hi g) := by
  refine casesCost k n _ (fun _ => widthRoutes k i h m)
    (fun y g b => ∃ f : Fin g.length ↪ Fin n, fixedRole k y i g f b)
    (fun y => roleQuote k y i n hi) ?_ (fun y g _ => roleCeiling k y i hi g)
  intro y b e
  have len := e.2
  have u : code (selected k n i h hh y b) ∈ (menu k n i h hh y).image code :=
    mem_image.mpr ⟨_,mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,e.1⟩,rfl⟩,rfl⟩
  have w := menuWide k hh last y _ u
  rw [selected,dif_pos e.1] at len w
  obtain ⟨a,_,_⟩ := (physicalShapes k n i h y b e.1 hh).choose_spec
  refine ⟨_,mem_filter.mpr ⟨?_,w⟩,
    injectRoles k y i hh b ⟨e.1.1.2, fun t _ v => e.1.1.1.1 t v,e.1.1.1.2⟩ _ a (len.trans_le short)⟩
  have g := Cover.enumerated a hh
  rw [len] at g
  exact List.mem_toFinset.mpr g
#print axioms canonicalSize
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
