import Uniform2754ChainWarmProofTraceRootStage
import Uniform2754ChainWarmProofTraceEmit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
namespace RootRates

abbrev Outcome := ℕ × Bool × ℕ

def possibilities (q : ℕ) : Finset Outcome :=
  let J := ((range (q+1)).filter (fun l => l≠0)).sigma fun l =>
    (univ : Finset Bool) ×ˢ range (l+1)
  J.image fun e => (e.1,e.2)

def node (e : Outcome) : Marked :=
  (rootKey (initialMark e.1)).next e.2.2 (if e.2.1 then 1 else 0)

def prior (s : Marked) : Outcome := ((parent s).live,decide (s.one=1),s.base.lit)

def routed (K : PolicyRow) : PolicyRow :=
  fun p s => K 7 (initialMark (parent s).live) && K p s

def numeratorAt (u q : ℕ) (e : Outcome) :=
  seedMass u q e.1 * wordLimb (digits e.1 e.2.1) e.2.2

theorem before (l j : ℕ) (z : Bool) (hj : j ≤ l) :
    prior (node (l,z,j)) = (l,z,j) := by
  cases z <;> simp [prior,node,parent,Key.next,rootKey,initialMark,Nat.add_sub_of_le hj]

theorem routing (K : PolicyRow) (l j : ℕ) (z : Bool) (hj : j ≤ l) :
    emit K l j z = chooseRow (routed K) 6 (node (l,z,j)) := by
  have e : (parent (node (l,z,j))).live = l := congrArg Prod.fst (before l j z hj)
  unfold emit chooseRow routed
  rw [e]
  by_cases h : K 7 (initialMark l)
  · simp [h,node]
  simp [h,node,Key.next]

theorem fibres {q : ℕ} (e : Outcome) (he : e ∈ possibilities q) :
    prior (node e) = e ∧ (node e).base.lit ≤ q := by
  obtain ⟨⟨l,z,j⟩,h,rfl⟩ := mem_image.mp he
  simp only [mem_sigma,mem_filter,mem_range,mem_product] at h
  exact ⟨before l j z (by omega),show j ≤ q by omega⟩

theorem expanded (u q : ℕ) (K : PolicyRow) :
    closed u q K = (fun f => ∑ e ∈ possibilities q,
      (numeratorAt u q e:ℚ)/((u^q*2^500:ℕ):ℚ) * f (chooseRow (routed K) 6 (node e))) := by
  funext f
  have inj : Function.Injective (fun (e : Σ _ : ℕ,Bool × ℕ) => (e.1,e.2)) := by
    rintro ⟨l,a⟩ ⟨m,b⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  unfold closed possibilities
  dsimp only
  rw [sum_image inj.injOn,sum_sigma,sum_filter]
  apply sum_congr rfl
  intro l _
  by_cases zero : l=0
  · simp [zero]
  have bo : (univ : Finset Bool) = {false,true} := by decide
  rw [if_neg zero,if_pos zero,sum_product,bo,sum_insert (by decide),sum_singleton,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := Nat.lt_succ_iff.mp (mem_range.mp hj)
  simp only [quote,numeratorAt,routing K l j _ h,Nat.cast_mul,Nat.cast_pow]
  ring

theorem submitted (u q k : ℕ) (K : PolicyRow) (hq : q ≤ 28) (hk : 0 < k) :
    let w := numeratorAt u q
    let d := u^q*2^500
    let J := possibilities q
    push u k q (lanes shelf (2^500) u) K 6 (seed u q K) =
      rowMass ((J.filter (fun e => routed K 6 (node e) ∧ 0 < w e)).image node)
        (fun s => w (prior s)) d +
      wild q d (lost (routed K) 6 J node w) := by
  rw [exactStage u q k K hq hk,expanded]
  exact dispatch _ _ _ _ _ _ _ _ (fun e he => (fibres e he).1) (fun e he => (fibres e he).2)

#print axioms submitted
