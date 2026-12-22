import Uniform2754OrderedRecordCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

variable {R A D : Finset (Fin n)} {k b l h j fuel : ℕ} {P : Policy}

instance codeDec : DecidableEq Code := Classical.typeDecidableEq _

def prepend (x : Piece) (c : Code) : Code :=
  ⟨x.1::c.layout,x.2.1++c.groups⟩

def listings (s r q f : ℕ) (p : Hybrid.Menu) : CarrierFinite.Mask → ℕ → Finset Code
  | [],_ => {⟨[],[]⟩}
  | a::ds,u =>
    (pieces s a (p a u) r q (Wide.Repair.quota s q f a u) u).biUnion fun x =>
      (listings s r q f p ds x.2.2).image (prepend x)

theorem listingsMem (R : Finset (Fin n)) {p : Hybrid.Menu}
    {m : CarrierFinite.Mask} {xs : List (Hybrid.Record (Fin n))}
    (ok : schema p r q f s m A xs) (legal : strict p r q f s m A xs) :
    (⟨xs.map sketch,(stamps s r m xs).map (summarizeStamp R)⟩ : Code) ∈
      listings s r q f p m A.card := by
  induction m generalizing A xs with
  | nil =>
    cases xs with
    | nil => exact mem_singleton_self _
    | cons => exact False.elim ok
  | cons a ds ih =>
    cases xs with
    | nil => exact False.elim ok
    | cons x xs =>
      rw [listings]
      refine mem_biUnion.mpr ⟨_,pieceMem R ok.1 legal.1,mem_image.mpr ⟨_,ih ok.2 legal.2,?_⟩⟩
      simp only [prepend,List.map_cons,stamps,List.map_append]

#print axioms listingsMem
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
