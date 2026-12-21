import Uniform2754OrderedTerms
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {M : Policies}
    {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Reentry.Uniform2754.HighSource
variable {p : Fin 44} {x : Ticket} {d : ℕ} {H : Ticket → Prop}



open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional
open Continuing (tickets)






theorem phaseWeights (lag : ℕ) :
    ∑ i∈Iic lag,1 / (2:ℚ)^depth lag i = 1 := by
  have eq : Iic lag = range (lag+1) := by
    ext i
    simp only [mem_Iic,mem_range]
    omega
  rw [eq]
  clear eq
  induction lag with
  | zero => norm_num [depth]
  | succ l ih =>
    rw [sum_range_succ] at ih
    rw [sum_range_succ,sum_range_succ]
    have same : ∑ i∈range l,1/(2:ℚ)^depth (l+1) i = ∑ i∈range l,1/(2:ℚ)^depth l i := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show depth (l+1) i = depth l i by unfold depth;omega]
    rw [same]
    refine Eq.trans ?_ ih
    simp only [depth,min_self,min_eq_left (Nat.le_succ _),pow_succ]
    ring

theorem exactPhase (e : Slice k A w j P .centered) (short : lag ≤ 3) (hi : j+1+lag ≤ 32)
    (le : i ≤ lag) :
    ((phase k A w (j+1) lag i).card:ℚ) = A.card * (1/(2:ℚ)^depth lag i) := by
  let D := phase k A w (j+1) lag
  have upper (r) : ((D r).card:ℚ) ≤ A.card * (1/(2:ℚ)^depth lag r) := by
    rw [←mul_div_assoc,mul_one]
    have sp := closedSparse (k:=k) (A:=A) (d:=j+1) (by omega) e.closed
    exact sparseCount (pieceSparse (w:=w) (i:=r) _ sp (filter_subset ..)
      (fun y hy => e.live rfl y (mem_filter.mp hy).1) short (by omega)
      (fun _ hy => (mem_filter.mp hy).2))
  have cover : A ⊆ (Iic lag).biUnion D := by
    intro y hy
    obtain ⟨r,hr,h⟩ := existsPiece _ _ _ lag (e.live rfl y hy)
    exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hy,h⟩⟩
  refine le_antisymm (upper i) (le_of_not_gt ?_)
  intro lt
  have small := sum_lt_sum (s:=Iic lag) (fun r _ => upper r) ⟨i,mem_Iic.mpr le,lt⟩
  rw [←mul_sum,phaseWeights,mul_one] at small
  have bound : A.card ≤ ∑ r∈Iic lag,(D r).card :=
    (card_le_card cover).trans card_biUnion_le
  exact (not_le.mpr small) (by exact_mod_cast bound)
#print axioms exactPhase
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
