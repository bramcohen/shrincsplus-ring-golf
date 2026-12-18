import Uniform2754ChainRadiusProofJointMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

open Polynomial

abbrev EarlyTables := Region → ℕ → ℚ[X]
abbrev LateTables := Region → ℕ → ℕ → ℚ[X]

structure Certificate (c : Cell) (q : ℕ) (d : Fin 4) (l v : Mask) (s : Selection) where
  left : EarlyTables
  right : LateTables
  lead : ∀ b r, Tracks (PackedRow.earlyQuote q c.withheldCount c.debits d l s)
    (earlyPart c.ctx b q r) (left b r)
  tail : ∀ b a r, Tracks (PackedRow.lateQuote q c.ctx.load c.limit v s)
    (latePart c.ctx b q a r) (right b a r)

def generic (c : Cell) (q : ℕ) (d : Fin 4) (l v : Mask) (s : Selection) :
    Certificate c q d l v s :=
  let A := fun b r => tracks_exists (earlyFinite q c.withheldCount c.debits d l s)
    (earlyPart c.ctx b q r)
  let B := fun b a r => tracks_exists (lateFinite q c.ctx.load c.limit v s)
    (latePart c.ctx b q a r)
  ⟨fun b r => Classical.choose (A b r),fun b a r => Classical.choose (B b a r),
    fun b r => Classical.choose_spec (A b r),fun b a r => Classical.choose_spec (B b a r)⟩

def packedBlend (freq : Code → ℕ) (m t : ℕ) (W : ℕ → ℚ)
    (s R q H c D j : ℕ) :=
  ((D.factorial * R.descFactorial s : ℕ):ℚ) *
  ∑ k ∈ range (D+1), Signed.mix (sleepers (q-(D+s)) (H-k-s)) (ChainRim.price c) j *
    jointValue freq m t (D-k) k W

def billNumber (freq : Code → ℕ) (m t : ℕ) (W : ℕ → ℚ)
    (ctx : Context) (q : ℕ) (p : EarlyTables) (u : LateTables) :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
    ∑ s ∈ range (ctx.extra+1),∑ r ∈ range (q+1),
      maskedCost q ctx.common (packedBlend freq m t W s ctx.extra ctx.dark ctx.recent ctx.active)
        (p b r*u b s r)

theorem numberEq {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (hn : n ≤ 28)
    (m t : ℕ) (W : ℕ → ℚ) (hm : m ≤ 28) (ht : t ≤ 28)
    (c : Cell) (l v : Mask) (s : Selection)
    (lim : c.ctx.common+c.ctx.extra ≤ n)
    (cert : Certificate c n d l v s) :
    fold freq m t W (fun cs => (plug c cs).bill n d l v s) =
      billNumber freq m t W c.ctx n cert.left cert.right := by
  have key : blended freq m t W = packedBlend freq m t W := by
    funext a R q H b D j
    exact ticketBlend P hn m t W hm ht a R q H b D j
  rw [foldBill freq m t W c n d l v s lim _ _ cert.lead cert.tail]
  simp only [slide,key,billNumber]


#print axioms numberEq
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
