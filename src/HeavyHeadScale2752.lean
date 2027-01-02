import HeavyHeadBatch2752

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

namespace Bundle
variable {B f} {J : Finset X} (t : B.Bundle f J x)
def key (S : Finset Arc) (p : Fin (t.k S) → Marker) : PairKey := (t.xs S,List.ofFn p)

def demand (S : Finset Arc) := B.cells (t.xs S)

def group (R : ℚ) (S : Finset Arc) : Small.Lists X where
  k := t.k S
  G := gaps S
  F := t.F S
  mon p := B.footprint (t.key S p) \ J
  donors := t.tails S
  scale := Model.falling R 2048 (S.card+t.k S) * Contacts.Sieve.Family.premium S /
    ↑(∏ j ∈ range (t.k S), (t.demand S-8*j))
  scale0 := by
    refine div_nonneg (mul_nonneg ?_ ?_) (Nat.cast_nonneg _)
    · exact div_nonneg (prod_nonneg fun _ _ => le_max_right _ _) (by positivity)
    exact prod_nonneg fun _ _ => zero_le_one.trans (Large.Direct.surcharge_ge _)

theorem scale (R : ℚ) (S : Finset Arc) (hs : S ∈ t.sets) :
    Scale (t.group R S) S.card (t.demand S) R (Contacts.Sieve.Family.premium S) :=
  ⟨prod_nonneg (fun _ _ => zero_le_one.trans (Large.Direct.surcharge_ge _)),t.zero S hs,le_rfl⟩

theorem charge (R : ℚ) (S : Finset Arc) (hs : S ∈ t.sets) (p : Fin (t.k S) → Marker)
    (hp : p ∈ t.F S) :
    B.fullPrice R (extra J x) (t.key S p) =
      (t.group R S).scale * ∏ j, Small.weight (gaps S) (p j) := by
  let U := B.footprint (t.key S p)
  have eq : U ∩ J = t.fixed S := t.common S hs p hp
  have inj : Set.InjOn x (U ∩ J : Finset X) := by rw [eq]; exact t.unique S hs
  obtain ⟨v,_⟩ := t.small S hs p hp
  have n : (U \ J).card = t.k S := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using (Fintype.card_congr v).symm
  have m : (U ∩ J).card = S.card :=
    (card_image_of_injOn inj).symm.trans (congrArg Finset.card
      ((congrArg (Finset.image x) eq).trans (t.coords S hs)))
  have card : U.card = S.card + t.k S := by
    have h := card_inter_add_card_sdiff U J
    rw [m,n] at h
    exact h.symm
  have mass : B.mass (t.key S p) = (∏ j, Small.weight (gaps S) (p j)) /
      ↑(∏ j ∈ range (t.k S), (t.demand S-8*j)) := by
    change coefficient (cellsAt (t.xs S)) (t.demand S) (List.ofFn p) = _
    rw [demand_prod,t.set_eq S hs]
  unfold fullPrice
  rw [mass,card,premium_product J x U inj,eq,t.coords S hs]
  dsimp only [group]
  simp only [div_eq_mul_inv]
  ac_rfl
end Bundle

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Bundle.scale
#print axioms MarkerTerms.Menus.Book.Bundle.charge
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
