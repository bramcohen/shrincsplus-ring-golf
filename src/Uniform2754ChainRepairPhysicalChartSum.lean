import Uniform2754ChainRepairPhysicalStripMass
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

def stripped {n : ℕ} (g q f : ℕ) (M : Policies) (T : ℕ → Table) (bs : List ℕ) :=
  ∀ s∈bs,∀ z : Lanes n,∀ W : Finset Anonymous,(∀ y∈W,y.live g q f s M z) →
    (∑ y∈W,y.cost s * T (s+4) y.P) ≤ T s (census z)

theorem noLabels {bs : List ℕ} {T : ℕ → Table}
    (nn : ∀ s,good (T s)) (fees : stripped (n:=n) g q f M T bs) :
    projected (n:=n) g q f M T bs := by
  intro s hs z U live
  let V := U.image (chart g s)
  let W := V.image (anon z)
  have vr (x) (hx : x∈V) : x.real g q f s M z := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact ⟨b,live _ hb,rfl⟩
  have wr (y) (hy : y∈W) : y.live g q f s M z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,vr _ hx,rfl⟩
  let Q := T (s+4)
  calc
    _ ≤ (scale (census z):ℚ) * (∑ x∈V,x.cost s*Q x.P / (census z).a.choose x.w.fresh) := by
      rw [mul_sum,←sum_fiberwise_of_maps_to (show ∀ b∈U,chart g s b∈V from
        fun b hb => mem_image_of_mem _ hb)]
      apply sum_le_sum
      intro x hx
      obtain ⟨b,hb,e⟩ := mem_image.mp hx
      exact chartMass (fun _ m => live _ (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)
        ⟨b,mem_filter.mpr ⟨hb,e⟩⟩ Q (nn _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine le_trans ?_ (fees s hs z W wr)
      rw [←sum_fiberwise_of_maps_to (show ∀ x∈V,anon z x∈W from fun x hx => mem_image_of_mem _ hx)]
      apply sum_le_sum
      intro y hy
      obtain ⟨x,hx,e⟩ := mem_image.mp hy
      exact stripMass (fun _ m => vr _ (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)
        ⟨x,mem_filter.mpr ⟨hx,e⟩⟩ Q (nn _)
#print axioms noLabels
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

