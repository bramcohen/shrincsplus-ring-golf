import HeavySiteOrder2752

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
variable (j : Turn) (a : Setting) (M : Fin 11 → Words.Mask)

theorem date_image : (line j a M).toFinset.image Fin.val = Paid.dates j.val a M := by
  ext t
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (on_line j a M v).mp (List.mem_toFinset.mp hv)
  intro h
  let v : Turn := ⟨t,(Paid.valid j.val a M h).1⟩
  exact mem_image.mpr ⟨v,List.mem_toFinset.mpr ((on_line j a M v).mpr h),rfl⟩

namespace Book
variable (B : Book X) (v : Data)

theorem product (rate : ∀ t ∈ line j a M, B.height t = Paid.unitRate v t.val) :
    ((((left j a M).map B.menu).map Menu.root ++
      ((right j a M).map B.menu).map Menu.root).map Root.H).prod =
    (∏ t ∈ Paid.before j.val a M, Paid.unitRate v t) *
      (∏ t ∈ Paid.afterSet j.val a M, Paid.unitRate v t) := by
  have eq :
      ((((left j a M).map B.menu).map Menu.root ++
        ((right j a M).map B.menu).map Menu.root).map Root.H) = (line j a M).map B.height := by
    simp only [line,List.map_append,List.map_map] <;> rfl
  rw [eq,Paid.partition,← date_image j a M,prod_image (show Set.InjOn Fin.val ↑(line j a M).toFinset from fun _ _ _ _ h => Fin.ext h),
    ← List.prod_toFinset B.height (unique j a M)]
  exact prod_congr rfl fun t h => rate t (List.mem_toFinset.mp h)

theorem root_order :
    ((left j a M).map B.menu).map Menu.root ++ ((right j a M).map B.menu).map Menu.root =
      (line j a M).map B.root := by
  simp only [line,List.map_append,List.map_map] <;> rfl

theorem collection (own : B.Owned) (R : Finset X)
    (sinks : ∀ x ∈ R, (B.layout.atSite x).role.root = none)
    (cs : List (Code X))
    (ok : cs ∈ Donor.Codes.choices B.scheme
      ((left j a M).map B.menu ++ B.menu j :: (right j a M).map B.menu).reverse) :
    ∃ A, collect B.scheme B.allowedEdge cs = some A ∧ Disjoint A R := by
  refine B.no_sink own _ (reversed j a M) cs ?_ R sinks
  simpa only [whole,List.map_reverse,List.map_append,List.map_cons] using ok

end Book
end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.date_image
#print axioms MarkerTerms.Menus.Book.product
#print axioms MarkerTerms.Menus.Book.root_order
#print axioms MarkerTerms.Menus.Book.collection
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
