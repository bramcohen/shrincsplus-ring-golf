import HeavyLastForest2752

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

open GuardPower.Exchange PhysicalRanks Target.Owners Donor
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Tips
open Menus Donor.Codes
variable {X : Type} [Fintype X] [DecidableEq X] (B : Menus.Book X)

theorem owner_choice (ts : List BandSites.Slot) (cs : List (Code X)) (A : Finset X)
    (ok : cs ∈ Donor.Codes.choices B.scheme (ts.map B.menu))
    (eq : collect B.scheme B.allowedEdge cs = some A) (x : X) (hx : x ∈ A) :
    ∃ t ∈ ts, ∃ c ∈ (B.menu t).picks, x ∈ B.scheme.sites c := by
  induction ts generalizing cs A with
  | nil =>
    simp only [List.map_nil,Donor.Codes.choices,mem_singleton] at ok
    subst cs
    simp only [collect,Option.some.injEq] at eq
    exact (notMem_empty x (eq.symm ▸ hx)).elim
  | cons t ts ih =>
    rw [List.map_cons,Donor.Codes.choices] at ok
    obtain ⟨⟨c,rest⟩,hc,rfl⟩ := mem_image.mp ok
    obtain ⟨pick,list⟩ := mem_product.mp hc
    change collect B.scheme B.allowedEdge (c :: rest) = some A at eq
    rw [collect] at eq
    cases e : collect B.scheme B.allowedEdge rest with
    | none => simp [e] at eq
    | some U =>
      simp only [e,Option.bind] at eq
      split at eq
      · have same := Option.some.inj eq
        rw [← same] at hx
        rcases mem_union.mp hx with old|here
        · obtain ⟨s,hs,g,hg,m⟩ := ih rest U list e old
          exact ⟨s,List.mem_cons_of_mem t hs,g,hg,m⟩
        exact ⟨t,List.mem_cons_self,c,pick,here⟩
      contradiction

theorem belongs (t : BandSites.Slot) (diff : t ≠ B.layout.first)
    (c : Code X) (hc : c ∈ (B.menu t).picks)
    (x : X) (hx : x ∈ B.scheme.sites c)
    (i : Fin 8) (role : (B.layout.atSite x).role = .marker t i) :
    ∃ U ∈ B.layout.markers t, x ∈ U := by
  change c ∈ B.picks t at hc
  rw [Menus.Book.picks,if_neg diff] at hc
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hc
  change x ∈ U at hx
  have valid := B.layout.member.mp hU
  rw [BandSites.Layout.valid,if_neg diff] at valid
  rcases valid with ⟨d,rfl,h⟩|⟨_,mem,_⟩
  · rw [mem_singleton] at hx
    subst d
    simp [role] at h
  exact ⟨U,mem,hx⟩

end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.owner_choice
#print axioms MarkerTerms.Tips.belongs
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
