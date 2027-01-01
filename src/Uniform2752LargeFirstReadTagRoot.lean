import Uniform2752LargeFirstReadRootPrice
import Uniform2752LargeFirstReadTagSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh UnionLaw BoundaryFrame Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {q : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (K : Consts) (T : ℕ → Terms)
    (D : Finset (List Arc)) (r : Ticket) (M : Fin 11 → Miss) (d : ℕ) (β : ℚ)
    (cost : PriceList P k j r M)

open Donor

def slotIndex (j : ℕ) (U : Finset ℕ) : Unit ⊕ ↥U → ℕ :=
  Sum.elim (fun _ => j) Subtype.val

theorem slotIndex_injective {U : Finset ℕ} (apart : j ∉ U) :
    Function.Injective (slotIndex j U) := by
  rintro (⟨⟩|a) (⟨⟩|b) e
  · rfl
  · exact (apart ((show j = b.val from e).symm ▸ b.property)).elim
  · exact (apart ((show a.val = j from e) ▸ a.property)).elim
  · exact congrArg Sum.inr (Subtype.ext e)

local notation "pathR" => Event.path k r

variable {X : Type} [Fintype X] [DecidableEq X]

theorem tag_root (U : Finset ℕ) (apart : j ∉ U)
    (fixed : ∀ xs ∈ D, nearTag xs = d → routeDates pathR j M xs = U)
    (first : Bundle P → Finset X) (fee : Bundle P → ℚ)
    (site : ↥U → Refresh.Pick → Finset X) (w : ↥U → Refresh.Pick → ℚ)
    (v : Root X) (u : ↥U → Root X)
    (one : ∀ A, v.coeff A = menuCoefficient (bundles P D d) first fee A)
    (many : ∀ i A, (u i).coeff A =
      menuCoefficient (Refresh.menu pathR j i.val (T i.val)) (site i) (w i) A)
    (E : X → X → Prop)
    (geo : ∀ y ∈ bundles P D d, ∀ a ∈ plans pathR U j T,
      let s := unionChoice first site (y,a)
      let date := slotIndex j U
      (∀ i z, date z < date i → Disjoint (s z) (s i)) ∧
      (∀ i z, ∀ x ∈ s i, ∀ t ∈ s z, E x t → date i < date z))
    (common : ∀ i, (u i).edge = v.edge)
    (b inc L : X → ℚ) (hb : ∀ x, 0 ≤ b x) (hi : ∀ x, 0 ≤ inc x)
    (price : ∀ z, b z + inc z + (∑ i, ∑ x, (u i).a x * (u i).edge x z) ≤ L z)
    (ord : ∀ i, selective (u i) L)
    (joint : v.simultaneous L inc) (R : Finset X)
    (term : ∀ xs ∈ D, nearTag xs = d → ∀ e : routeDates pathR j M xs = U,
      ∀ m ∈ plans pathR (routeDates pathR j M xs) j T,
      ∀ a ∈ Contacts.Sieve.Small.supported (P.len xs) univ,
        let n : ↥U → Refresh.Pick := e ▸ m
        β * (pickCost (routeDates pathR j M xs) K T m *
          listFee (gaps xs.toFinset) (P.need xs) a * cost xs m a) ≤
          (fee ⟨xs,a⟩ * ∏ i, w i (n i)) *
            cappedDirect E b v.edge R (first ⟨xs,a⟩ ∪ univ.biUnion (fun i => site i (n i)))) :
    taggedPrice P k j K T D r M d β cost ≤
      v.H * (∏ i, (u i).H) * plain L R := by
  refine le_trans ?_ (root_price (bundles P D d) first fee
    (fun i : ↥U => Refresh.menu pathR j i.val (T i.val)) site w v u one many E
    (slotIndex j U) (slotIndex_injective j apart) geo common b inc L hb hi price ord joint R)
  exact tag_sum P k j K T D r M d β cost U fixed
    (fun y n => (fee y * ∏ i, w i (n i)) *
      cappedDirect E b v.edge R (first y ∪ univ.biUnion (fun i => site i (n i)))) term

#print axioms tag_root
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
