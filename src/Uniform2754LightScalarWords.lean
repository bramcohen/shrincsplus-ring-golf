import Uniform2754LightWordBank
import Uniform2754LightShiftStamp
import Uniform2754LightShiftStack

/-! UNTESTED. One scalar schedule per word. Mass and payload are
separate obligations so the kernel can release memory between them. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open _root_.Uniform2754.Small.Packed (limb)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
namespace FeeArrays

open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
namespace TicketWord

def frontAt (q : ℕ) (d : Fin 4) (k b μ : ℕ) (big : Bool) (n B : ℕ) :=
  let m := LightMaskList.maskOf k
  if μ = 0 then PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General.combinedPrice n B q d (q-b) big (earlyStart n B q d m big) n
  else shiftedPrice μ n B q d (q-b) m big n

def backAt (q : ℕ) (shift : Bool) (lim v : ℕ) (big : Bool) (n B : ℕ) :=
  let m := LightMaskList.maskOf v
  let l := indexLimit v lim
  if shift then shiftRear n B q l m big n else rearValue n B q l m big n

theorem frontAt_eq (q : ℕ) (d : Fin 4) (k b μ : ℕ) (big : Bool) (n B : ℕ) (hn : n ≤ 28) :
    frontStream q d k b μ big n n B = frontAt q d k b μ big n B := by
  by_cases h : μ = 0
  · simp only [frontStream, frontAt, if_pos h]
    exact fullFront n B q d (q-b) _ big n hn
  · simp only [frontStream, frontAt, if_neg h]
    exact shiftedPrice_eq μ n B q d (q-b) _ big n hn

theorem backAt_eq (q : ℕ) (shift : Bool) (lim v : ℕ) (big : Bool) (n B : ℕ) (hn : n ≤ 28) :
    backStream q shift lim v big n n B = backAt q shift lim v big n B := by
  cases shift
  · exact fullBack n B q (indexLimit v lim) (LightMaskList.maskOf v) big n hn
  · exact shiftRear_eq n B q (indexLimit v lim) (LightMaskList.maskOf v) big n

theorem front_valid (q : ℕ) (d : Fin 4) (k b μ : ℕ) (big : Bool) (n : ℕ)
    (hn : n ≤ 28) (z : TicketWord)
    (mass : frontAt q d k b μ big n 1 < z.base)
    (payload : frontAt q d k b μ big n z.base = z.value) :
    z.Valid (frontStream q d k b μ big n) n := by
  simp only [Valid, frontAt_eq q d k b μ big n 1 hn, frontAt_eq q d k b μ big n z.base hn]
  exact ⟨mass, payload⟩

theorem back_valid (q : ℕ) (shift : Bool) (lim v : ℕ) (big : Bool) (n : ℕ)
    (hn : n ≤ 28) (z : TicketWord)
    (mass : backAt q shift lim v big n 1 < z.base)
    (payload : backAt q shift lim v big n z.base = z.value) :
    z.Valid (backStream q shift lim v big n) n := by
  simp only [Valid, backAt_eq q shift lim v big n 1 hn, backAt_eq q shift lim v big n z.base hn]
  exact ⟨mass, payload⟩

#print axioms front_valid
#print axioms back_valid
end TicketWord
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
