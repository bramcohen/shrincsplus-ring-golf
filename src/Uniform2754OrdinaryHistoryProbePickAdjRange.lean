import Uniform2754OrdinaryHistoryProbePickAdjDot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed

section
abbrev Vectors := List (ℚ × ℚ)

theorem mixCat (A B : Vectors) (f : ℕ → ℚ) (i : ℕ) :
    mix (A ++ B) f i = mix A (mix B f) i := by
  induction A generalizing i with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append,mix,ih]

def entry (d e s R r : ℕ) (cs : List Block) (Y : Vectors) (X : ℕ → Vectors)
    (f : ℕ → ℚ) (h : ℕ) :=
  let D := d + (e-r)
  ((h.choose r * e.descFactorial r * D.factorial * R.descFactorial s : ℕ) : ℚ) *
    aggregate cs (fun a k => if a=D then dot Y.length (coeff Y)
      (mix (X k) f) (h-r) else 0)

theorem adjEntry (A Y : Vectors) (X : ℕ → Vectors) (e s R r : ℕ) (cs : List Block)
    (f : ℕ → ℚ) :
    mix A (bill A.length e s R r cs (fun i k => mix (Y ++ X k) f i)) 0 =
    ∑ h ∈ range (A.length+1),coeff A h * entry A.length e s R r cs Y X f h := by
  rw [mixDot,dot]
  apply sum_congr rfl
  intro h _
  simp only [Nat.zero_add,entry,bill,mixCat,mixDot Y]
end

variable {D G N W : Type} [Fintype D] [Fintype G] [Fintype N] [Fintype W]
    [DecidableEq D] [DecidableEq G] [DecidableEq N] [DecidableEq W]

def feasible (d e s n m r : ℕ) :=
  d ≤ n ∧ e ≤ n+m ∧ s ≤ m ∧ s ≤ e ∧ r ≤ d ∧ r ≤ e-s ∧ d+(e-s-r) ≤ n

theorem feasibleSide (B : Finset G) (r : ℕ) (y : Side D N W B)
    (hy : y ∈ rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r) :
    feasible (Fintype.card D) (Fintype.card G) B.card (Fintype.card N) (Fintype.card W) r := by
  have dh := Fintype.card_le_of_embedding y.1
  have eh := Fintype.card_le_of_embedding (pack B y).2
  rw [Fintype.card_sum] at eh
  have sh := Fintype.card_le_of_embedding y.2.2
  rw [Fintype.card_coe] at sh
  have parts := card_le_univ (support y)
  have small := card_le_univ (whereShared y)
  have earlier := card_le_univ (earlyShared y)
  rw [supportCard,Fintype.card_coe,card_compl,(mem_filter.mp hy).2.2] at parts
  rw [Fintype.card_coe,card_compl,(mem_filter.mp hy).2.2] at small
  rw [earlyCount,(mem_filter.mp hy).2.2] at earlier
  exact ⟨dh,eh,sh,card_le_univ B,earlier,small,parts⟩

def channel (d e s : ℕ) :=
  if d>12 ∨ e>12 then if s>3 then 3 else 2 else if s>3 then 1 else 0

theorem capacity (d e s n m r : ℕ) (h : feasible d e s n m r) :
    d+e-r ≤ n+m ∧ (channel d e s < 2 → d+e-r ≤ 24) ∧
    (channel d e s = 0 → s ≤ 3) := by
  unfold feasible at h
  unfold channel
  by_cases p : d>12 ∨ e>12 <;> by_cases t : s>3 <;>
    simp only [if_pos,if_neg,p,t,↓reduceIte] <;> omega
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
