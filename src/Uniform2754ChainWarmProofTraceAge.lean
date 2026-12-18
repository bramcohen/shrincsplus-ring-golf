import Uniform2754ChainWarmProofTraceSeed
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

structure Arrival where
  y : Marked
  tagged : ℕ
  ordinary : ℕ
  extra : ℕ
  deriving DecidableEq

def Arrival.key (a : Arrival) : Key :=
  compress a.y (a.tagged + a.ordinary + a.extra) (a.tagged + a.ordinary) a.tagged

def Arrival.legal (a : Arrival) (q : ℕ) :=
  young a.y = a.y ∧ Sound a.y q ∧ a.tagged ≤ a.y.two ∧
  a.ordinary ≤ a.y.base.two - a.y.two

def retrieve (b : Key) (h : ℕ) : Arrival :=
  ⟨⟨⟨b.live,b.one,b.two+b.late,0⟩,b.markOne,b.markTwo+h,0⟩,h,b.late-h,b.arrivals-b.late⟩

theorem Arrival.restore {q : ℕ} {a : Arrival} (ha : a.legal q) :
    retrieve a.key a.tagged = a ∧ a.tagged ≤ 1 := by
  rcases a with ⟨⟨⟨l,i,j,c⟩,x,y,z⟩,h,o,e⟩
  simp only [Arrival.legal,young,Sound,Counts.size,Marked.mk.injEq,Counts.mk.injEq] at ha
  have a₁ : j - (h + o) + (h + o) = j := by omega
  have a₂ : y - h + h = y := by omega
  have a₃ : c = 0 := by omega
  have a₄ : z = 0 := by omega
  constructor
  · simp [retrieve,Arrival.key,compress,a₁,a₂,a₃,a₄]
  change h ≤ 1
  omega

/-- No compressed key can have more than two different contributors. -/
theorem atMostTwo {q : ℕ} (I : Finset Arrival) (valid : ∀ a ∈ I,a.legal q)
    (w : Arrival → ℕ) (b : Key) :
    ∑ a ∈ I.filter (fun a => a.key=b), w a ≤
      (if retrieve b 0 ∈ I ∧ (retrieve b 0).key=b then w (retrieve b 0) else 0) +
      (if retrieve b 1 ∈ I ∧ (retrieve b 1).key=b then w (retrieve b 1) else 0) := by
  let f := fun a => if a ∈ I ∧ a.key=b then w a else 0
  have neq : retrieve b 0 ≠ retrieve b 1 := fun e =>
    Nat.zero_ne_one (congrArg Arrival.tagged e)
  calc
    _ = ∑ a ∈ I.filter (fun a => a.key=b), f a := by
      apply sum_congr rfl
      intro a ha
      exact (if_pos (mem_filter.mp ha)).symm
    _ ≤ ∑ a ∈ ({retrieve b 0,retrieve b 1}:Finset Arrival),f a := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros;exact Nat.zero_le _)
      intro a ha
      obtain ⟨hi,rfl⟩ := mem_filter.mp ha
      obtain ⟨e,h⟩ := Arrival.restore (valid a hi)
      simp only [mem_insert,mem_singleton]
      rcases show a.tagged=0 ∨ a.tagged=1 by omega with h|h <;> rw [h] at e
      · exact Or.inl e.symm
      exact Or.inr e.symm
    _ = _ := by rw [sum_insert (by simpa using neq),sum_singleton]

#print axioms atMostTwo

theorem gatherTwo {q : ℕ} (I : Finset Arrival) (J : Finset Key)
    (w : Arrival → ℕ) (v : Key → ℕ) (den : ℕ)
    (valid : ∀ a ∈ I,a.legal q)
    (cover : ∀ a ∈ I,0 < w a → a.key ∈ J)
    (total : ∀ b ∈ J, (if retrieve b 0 ∈ I ∧ (retrieve b 0).key=b then w (retrieve b 0) else 0) +
      (if retrieve b 1 ∈ I ∧ (retrieve b 1).key=b then w (retrieve b 1) else 0) ≤ v b) :
    Dominates (fun f : Slot → ℚ => ∑ a ∈ I,(w a:ℚ)/den * f (.inl a.key))
      (keyMass J v den) := by
  intro f nn
  exact gather I J Arrival.key w v den cover
    (fun b hb => (atMostTwo I valid w b).trans (total b hb))
    (fun b => f (.inl b)) (fun b => nn _)

#print axioms gatherTwo
