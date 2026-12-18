import Uniform2754ChainRepairPhysicalLaneSum
import Uniform2754ChainRepairPhysicalChartSum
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
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid
variable {g q f : ℕ} {M : Policies} {z : Lanes n} {b c : Bin n}
variable {x : Chart n} {U : Finset (Bin n)}

def accepts {n : ℕ} (g q f s : ℕ) (M : Policies) (S : Rolling.Step) :=
  ∀ z : Lanes n,∀ p : Census,∀ U : Finset Strip,
    (∀ t∈U,∃ y : Anonymous,y.live g q f s M z ∧ y.P=p ∧ y.strip=t) →
    U.Nonempty → p ∈ S.source ∧
      (∑ t∈U,Rolling.lane (decide (s=32)) t.block p (census z)) ≤ Rolling.entry S p (census z)

theorem coverLanes {V : Finset Anonymous} {p : Census} {S : Rolling.Step}
    (live : ∀ y∈V,y.live g q f s M z) (same : ∀ y∈V,y.P=p)
    (nonempty : V.Nonempty) (h : accepts (n:=n) g q f s M S) :
    p ∈ S.source ∧ (∑ y∈V,y.cost s) ≤ Rolling.entry S p (census z) := by
  let W := V.image Anonymous.strip
  have active (t) (ht : t∈W) : ∃ y : Anonymous,y.live g q f s M z ∧ y.P=p ∧ y.strip=t := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact ⟨y,live _ hy,same _ hy,rfl⟩
  obtain ⟨mem,price⟩ := h z p W active (nonempty.image _)
  refine ⟨mem,le_trans ?_ price⟩
  rw [←sum_fiberwise_of_maps_to (show ∀ y∈V,y.strip∈W from fun y hy => mem_image_of_mem _ hy)]
  apply sum_le_sum
  intro t ht
  obtain ⟨y,hy,e⟩ := mem_image.mp ht
  exact laneSum (fun _ m => live _ (mem_filter.mp m).1)
    (fun _ m => ⟨(mem_filter.mp m).2,same _ (mem_filter.mp m).1⟩) ⟨y,mem_filter.mpr ⟨hy,e⟩⟩

theorem combined {V : Finset Anonymous} {S : Rolling.Step} {T : Table}
    (live : ∀ y∈V,y.live g q f s M z)
    (h : accepts (n:=n) g q f s M S) (nn : good T) :
    (∑ y∈V,y.cost s*T y.P) ≤ Rolling.roll S T (census z) := by
  let W := V.image Anonymous.P
  have bill (p) (hp : p∈W) :
      p∈S.source ∧ (∑ y∈V.filter (fun y => y.P=p),y.cost s) ≤ Rolling.entry S p (census z) := by
    obtain ⟨y,hy,e⟩ := mem_image.mp hp
    exact coverLanes (fun _ m => live _ (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)
      ⟨y,mem_filter.mpr ⟨hy,e⟩⟩ h
  have sub : W⊆S.source := fun _ m => (bill _ m).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun p => T p * Rolling.entry S p (census z))
    sub (fun p hp _ => mul_nonneg (nn _) (entryNN S hp _)))
  rw [←sum_fiberwise_of_maps_to (show ∀ y∈V,y.P∈W from fun y hy => mem_image_of_mem _ hy)]
  apply sum_le_sum
  intro p hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bill p hp).2 (nn _))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2,mul_comm])
#print axioms combined
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

