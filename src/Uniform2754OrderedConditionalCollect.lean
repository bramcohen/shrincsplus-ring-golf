import Uniform2754OrderedConditionalExtras
import Uniform2754OrderedConditionalBudget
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

open _root_.Uniform2754.OrderedAssign.Prefix
open Reentry.Partial.Ordered
variable {t lag : ℕ}

theorem collect (st : Fin n → Paired.Status) (g : List Tile) (d : ℕ)
    (W : Fin n → ℚ) (eligibleSet : Finset (Fin n))
    (eq : ∀ a, sliceFee t lag g.length (st a) =
      if a ∈ eligibleSet then W a else 0) :
    (∑ f, markers t lag st g f * remainingPicks W f d) =
      convolution (coeff W eligibleSet) (coeff W eligibleSetᶜ) g.length d := by
  have a := appendCost W (markers t lag st g) (Fin d)
  have b := combine (Fin g.length) (Fin d) W eligibleSet eligibleSetᶜ disjoint_compl_right
  rw [Fintype.card_fin] at a
  rw [Fintype.card_fin,Fintype.card_fin] at b
  rw [a,←b,_root_.Uniform2754.OrderedAssign.Prefix.eligible,splitPicks,union_compl,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.prod_sum_type]
  change (∏ i, sliceFee t lag g.length (st (u (.inl i)))) * _ = _
  split
  next ok =>
    exact congrArg (· * ∏ i, W (u (.inr i))) (prod_congr rfl fun i _ => by
      rw [eq,if_pos (ok.1 i)])
  next bad =>
    obtain ⟨i,ne⟩ : ∃ i, u (.inl i) ∉ eligibleSet := by
      by_contra! h
      exact bad ⟨h,fun _ => mem_univ _⟩
    rw [prod_eq_zero (mem_univ i) (by rw [eq,if_neg ne]),zero_mul]

theorem collectBase (st : Fin n → Paired.Status) (g : List Tile) (t lag d : ℕ) :
    (∑ f, markers t lag st g f * remainingPicks (point t lag ∘ st) f d) =
      tariff t lag g.length d st := by
  have a := appendCost (point t lag ∘ st) (markers t lag st g) (Fin d)
  rw [Fintype.card_fin] at a
  exact a.trans (quote t lag g.length d st)
#print axioms collect
#print axioms collectBase
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
