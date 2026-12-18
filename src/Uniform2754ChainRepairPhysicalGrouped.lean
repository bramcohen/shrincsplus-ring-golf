import Uniform2754ChainRepairPhysicalJoinRate
import Uniform2754ChainRepairPhysicalRollup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [Fintype I] [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

def Bin.available (g q f d : ℕ) (M : Policies) (z : Lanes n) (b : Bin n) :=
  ∃ u : Leg n,u.source g d=z ∧ u.valid g q f d M ∧ groupOf g d u=b

def projected {n : ℕ} (g q f : ℕ) (M : Policies) (T : ℕ → Table) (bs : List ℕ) :=
  ∀ d∈bs,∀ z : Lanes n,∀ U : Finset (Bin n), (∀ b∈U,b.available g q f d M z) →
    (∑ b∈U,b.normalized g d * T (d+4) b.P) ≤ (scale (census z):ℚ)*T d (census z)

def rescale (T : ℕ → Table) (d : ℕ) (p : Lanes n) :=
  (scale (census p):ℚ) * T d (census p)

theorem contracted {bs : List ℕ} (dates : calendar s bs)
    {g q f : ℕ} {M : Policies} {T : ℕ → Table}
    (nonneg : ∀ d,good (T d)) (fees : projected (n:=n) g q f M T bs) :
    recurring g q f M (rescale (n:=n) T) bs := by
  intro d hd z U use
  let W := U.image (groupOf g d)
  have good (b) (hb : b∈W) : b.available g q f d M z := by
    obtain ⟨u,h,rfl⟩ := mem_image.mp hb
    exact ⟨u,(use u h).1,(use u h).2,rfl⟩
  refine le_trans ?_ (fees d hd z W good)
  rw [←sum_fiberwise_of_maps_to (show ∀ u∈U,groupOf g d u∈W from
    fun u hu => mem_image_of_mem _ hu)]
  apply sum_le_sum
  intro b hb
  obtain ⟨u,hu,e⟩ := mem_image.mp hb
  exact massOf (tiny dates d hd) (T (d+4)) (nonneg _) (fun _ m => (mem_filter.mp m).2)
    (fun _ m => (use _ (mem_filter.mp m).1).1)
    (fun _ m => (use _ (mem_filter.mp m).1).2.2.2.2.1) ⟨u,mem_filter.mpr ⟨hu,e⟩⟩

#print axioms contracted
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

