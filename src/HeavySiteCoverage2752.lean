import HeavySiteLate2752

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
open Contacts.Sieve.Later Contacts.Sieve.Columns.Fanout Uniform2752InteriorBandTariff
variable {q : ℕ} (B : Book X) (k : Fin 3) (a : Bucket q) (r : Ticket) (t : Turn)

structure PolynomialSites where
  frame : FrameOf
  outer : frame.site = Cover.outer (Event.path k r) t.val
  key : X → Key
  S : Finset X
  grid : B.GridSites t frame key S
  z : ℕ
  v : ℕ
  d : ℕ
  vz : Wave.valid q z
  book : Wave.Cyclic.Book q z v d
  K : Uniform2752InteriorBandTariff.Consts
  hu : 0 < K.weight
  c : ℕ
  eq : c = (Wave.coverage q z v d).getD t.val 0
  ok : Contacts.Sieve.Later.Words.complete K q c = true
  fam : B.layout.markers t = family key S (polynomial K q c)
  wt : ∀ U ∈ B.layout.markers t, B.layout.coeff t U =
    Contacts.Sieve.Later.coeff K.weight (polynomial K q c) (shape key U)

structure Coverage : Prop where
  single : B.Singletons k r t
  middle : B.layout.first < t → t.val < 36 → Nonempty (B.PolynomialSites (q:=q) k r t)
  last : B.layout.first < t → 36 ≤ t.val → ∃ frame b name, B.LateSites k r t frame b name

theorem paid_score (free : Setting) (u : MarkerTerms.Term q)
    (paid : t.val ∈ Paid.dates B.layout.first.val free (Meeting.actual k a r))
    (reg : Event.regular k a r) (preOK : Paid.prior k B.layout.first.val a r)
    (casesAt : B.Coverage (q:=q) k r t) :
    1 ≤ score B.scheme (test u (B.seen k a)) (B.menu t) := by
  have diff : t ≠ B.layout.first := fun e =>
    (Paid.valid _ _ _ paid).2 (congrArg Fin.val e)
  refine Paid.Witness.actual_score k B.layout.first.val B.scheme (B.menu t)
    (test u (B.seen k a)) a r free t.val paid reg preOK
    (B.single_pass k a r t u diff casesAt.single) ?_ ?_
  · intro after early nd no
    obtain ⟨h⟩ := casesAt.middle after early
    exact B.ordinary_pass k a r t free u paid reg after early nd no h.frame h.outer h.key
      h.S h.grid h.vz h.book h.K h.hu h.c h.eq h.ok h.fam h.wt
  intro late after _ _
  obtain ⟨_,_,_,h⟩ := casesAt.last after late
  exact B.late_pass k a r t u after h

theorem all_paid (free : Setting) (u : MarkerTerms.Term q)
    (reg : Event.regular k a r) (preOK : Paid.prior k B.layout.first.val a r)
    (M : Fin 11 → Words.Mask) (eq : M = Meeting.actual k a r)
    (sites : ∀ v ∈ line B.layout.first free M, B.Coverage (q:=q) k r v) :
    ∀ m ∈ (left B.layout.first free M).map B.menu ++ (right B.layout.first free M).map B.menu,
      1 ≤ score B.scheme (test u (B.seen k a)) m := by
  subst M
  rw [← List.map_append]
  intro m hm
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  exact B.paid_score k a r v free u ((on_line _ _ _ v).mp hv) reg preOK (sites v hv)
end Book

end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.Book.paid_score
#print axioms MarkerTerms.Menus.Book.all_paid
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
