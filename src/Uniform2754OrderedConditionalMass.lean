import Uniform2754OrderedConditionalPrice
import Uniform2754OrderedNearRows
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

open Paired.Forest.Single Paired.Forest.Single.Prefix
open Contacts Paths Paired.Forest Paired.Forest.Single.Native Partial Paired Paired.Cut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

variable {n j B : ℕ} {k : Fin 3} {m : Fin 9} {S : Schedule}
    {z : Core k} {A : Fin n → Finset (Core k)} {s : Ranks (Fin n)}
    {x : Ticket} {b : Bucket n}
open Return.OrbitBill

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {g : List Tile} {d : ℕ}

open Continuing

variable {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {st : Fin n → Paired.Status} {date : Fin n → ℤ} {inner : Fin n}


namespace Conditional

open Reentry.Partial.Ordered
variable {lag : ℕ}

theorem markedMass (packet : LivePacket k A (routeOf k z) j M st date inner)
    (hw : ((routeOf k z).site 0).val < Event.width k)
    (lo : 27 ≤ j+1) (hi : j+1 ≤ 32) (hl : lag ≤ 3)
    (short : g.length ≤ 10) (legal : ∀ b, (g.get b).1+2 ≤ g.length)
    (f : Fin g.length ↪ Fin n) :
    mass (pinSets j z A g f) ≤
      ((∏ a, M a) * ∏ i, sliceFee (j+1) lag g.length (st (f i))) /
      Fintype.card (Fin n → Core k) := by
  let W := fun a => sliceFee (j+1) lag g.length (st a)
  let C := fun a => if a ∈ univ.image f then W a else 1
  let U := pinSets j z A g f
  have bound (a : Fin n) : ((U a).card:ℚ) ≤ M a * C a := by
    unfold C
    split
    next h =>
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have limit := legal i
      apply sparseCount (p:=routeOf k) (d:=j+1+(g.get i).1)
      exact markedSlice (x:=(g.get i).2) hw (packet.stage _) (filter_subset ..)
        lo (by omega) limit short hl (fun v hv => (mem_filter.mp hv).2 i rfl)
    rw [mul_one]
    exact (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans (packet.stage a).mass
  have chars : (∏ a, C a) = ∏ i, W (f i) := by
    rw [←prod_subset (subset_univ (univ.image f)) (fun a _ h => if_neg h),
        prod_image f.injective.injOn]
    exact prod_congr rfl fun i hi => if_pos (mem_image_of_mem f hi)
  unfold mass
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Fintype.card_piFinset,Nat.cast_prod,←chars,←prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun a _ => bound a)
#print axioms markedMass
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
