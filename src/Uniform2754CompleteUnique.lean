import Uniform2754CompleteCurve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

theorem shapesUnique (n : ℕ) : (shapesUpTo n).Nodup := by
  unfold shapesUpTo
  apply List.Nodup.filter
  refine List.nodup_flatMap.mpr ⟨fun x0 _ => ?_, List.nodup_range.imp ?_⟩
  swap
  · intro a b ne t ha hb
    simp only [List.mem_flatMap,List.mem_map] at ha hb
    rcases ha with ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩
    rcases hb with ⟨_,_,_,_,_,_,_,_,_,_,e⟩
    exact ne (congrArg (fun z : CarrierAccept.Shape => z.1) e.symm)
  refine List.nodup_flatMap.mpr ⟨fun x1 _ => ?_, List.nodup_range.imp ?_⟩
  swap
  · intro a b ne t ha hb
    simp only [List.mem_flatMap,List.mem_map] at ha hb
    rcases ha with ⟨_,_,_,_,_,_,_,_,rfl⟩
    rcases hb with ⟨_,_,_,_,_,_,_,_,e⟩
    exact ne (congrArg (fun z : CarrierAccept.Shape => z.2.1) e.symm)
  refine List.nodup_flatMap.mpr ⟨fun x2 _ => ?_, List.nodup_range.imp ?_⟩
  swap
  · intro a b ne t ha hb
    simp only [List.mem_flatMap,List.mem_map] at ha hb
    rcases ha with ⟨_,_,_,_,_,_,rfl⟩
    rcases hb with ⟨_,_,_,_,_,_,e⟩
    exact ne (congrArg (fun z : CarrierAccept.Shape => z.2.2.1) e.symm)
  refine List.nodup_flatMap.mpr ⟨fun x3 _ => ?_, List.nodup_range.imp ?_⟩
  swap
  · intro a b ne t ha hb
    simp only [List.mem_flatMap,List.mem_map] at ha hb
    rcases ha with ⟨_,_,_,_,rfl⟩
    rcases hb with ⟨_,_,_,_,e⟩
    exact ne (congrArg (fun z : CarrierAccept.Shape => z.2.2.2.1) e.symm)
  refine List.nodup_flatMap.mpr ⟨fun x4 _ => ?_, List.nodup_range.imp ?_⟩
  swap
  · intro a b ne t ha hb
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_,_,rfl⟩
    rcases hb with ⟨_,_,e⟩
    exact ne (congrArg (fun z : CarrierAccept.Shape => z.2.2.2.2.1) e.symm)
  exact List.nodup_range.map fun a b e => congrArg (fun z : CarrierAccept.Shape => z.2.2.2.2.2) e

#print axioms shapesUnique

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
