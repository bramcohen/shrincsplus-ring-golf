import Uniform2754LightFrontStride
import Uniform2754LightBack28
import Uniform2754LightWordBank

/-! UNTESTED. The packed reference bank uses a scalar schedule
through row 28. Stored mass and payload facts can replace any row. -/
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

def packAt (f : ℕ → ℕ) : TicketWord :=
  let B := 2^((f 1).log2+1)
  ⟨B, f B⟩

theorem packAt_valid {f : ℕ → ℕ} {w : BatchMenu.Stream} {n : ℕ}
    (eq : ∀ B, w n B = f B) : (packAt f).Valid w n := by
  constructor
  · rw [eq]
    exact Nat.lt_log2_self
  · exact eq _

def fastFront (q : ℕ) : Front :=
  fun d k b μ big n => packAt fun B =>
    front28 μ 0 B q d (q-b) (LightMaskList.maskOf k) big n

def fastBack (q : ℕ) : Back :=
  fun shift lim v big n => packAt fun B =>
    back28 shift n B q (indexLimit v lim) (LightMaskList.maskOf v) big n

theorem frontStream_scalar (q : ℕ) (d : Fin 4) (k b μ : ℕ) (big : Bool)
    (n : ℕ) (hn : n ≤ 28) (B : ℕ) :
    frontStream q d k b μ big n n B =
      front28 μ 0 B q d (q-b) (LightMaskList.maskOf k) big n := by
  rw [← front28_stride μ n B q d (q-b) (LightMaskList.maskOf k) big n hn]
  unfold frontStream
  by_cases h : μ = 0
  · subst μ
    exact front28_plain n B q d (q-b) (LightMaskList.maskOf k) big n hn
  · simp only [if_neg h]
    exact front28_shift μ n B q d (q-b) (LightMaskList.maskOf k) big n hn

theorem valid_front_scalar (z : TicketWord) (q : ℕ) (d : Fin 4) (k b μ : ℕ)
    (big : Bool) (n : ℕ) (hn : n ≤ 28) :
    z.Valid (frontStream q d k b μ big n) n ↔
      front28 μ 0 1 q d (q-b) (LightMaskList.maskOf k) big n < z.base ∧
      front28 μ 0 z.base q d (q-b) (LightMaskList.maskOf k) big n = z.value := by
  simp only [Valid, frontStream_scalar q d k b μ big n hn]

theorem valid_back_scalar (z : TicketWord) (q : ℕ) (shift : Bool) (lim v : ℕ)
    (big : Bool) (n : ℕ) :
    z.Valid (backStream q shift lim v big n) n ↔
      back28 shift n 1 q (indexLimit v lim) (LightMaskList.maskOf v) big n < z.base ∧
      back28 shift n z.base q (indexLimit v lim) (LightMaskList.maskOf v) big n = z.value := by
  have h (B : ℕ) : backStream q shift lim v big n n B =
      back28 shift n B q (indexLimit v lim) (LightMaskList.maskOf v) big n :=
    back28_eq shift n B q (indexLimit v lim) (LightMaskList.maskOf v) big n
  simp only [Valid, h]

theorem fastFront_ok (q : ℕ) (inc : Bool) (hq : q ≤ 28) : FrontOK q inc (fastFront q) := by
  have valid (d : Fin 4) (k b μ : ℕ) (big : Bool) (n : ℕ) (hn : n ≤ 28) :
      (fastFront q d k b μ big n).Valid (frontStream q d k b μ big n) n := by
    unfold fastFront
    apply packAt_valid
    exact frontStream_scalar q d k b μ big n hn
  simp only [FrontOK]
  intro d k b _ _ hb t _ big n hn _
  exact valid d k b _ big n (hn.trans (hb.trans hq))

theorem fastBack_ok (q : ℕ) : BackOK q (fastBack q) := by
  intro shift lim v _ _ big n _ _
  unfold fastBack
  apply packAt_valid
  intro B
  exact back28_eq shift n B q (indexLimit v lim) (LightMaskList.maskOf v) big n

theorem fast_bank (q : ℕ) (inc : Bool) (hq : q ≤ 28) :
    Certified (bank q inc (fastFront q) (fastBack q)) q inc :=
  certified (fastFront_ok q inc hq) (fastBack_ok q)

#print axioms fast_bank
end TicketWord
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
