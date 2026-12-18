import Uniform2754ChainActiveRank
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

abbrev Matrix := ℕ → ℕ → ℕ → ℕ

def contract (size : ℕ) (M : Matrix) (V : ℕ → ℕ → ℕ → ℚ) :=
  ∑ a ∈ range (size+1), ∑ c ∈ range (size+1-a), ∑ j ∈ range 13, (M a c j:ℚ)*V a c j

def bill (b n t l : ℕ) (prior : Kind → ℕ) (G : CountTable) (i : ℕ) (M : Matrix) :=
  contract (n+(t+l)) M (fun a c j =>
    G (advance prior (destCounts (n+(t+l)) a c) t l) (lane i (t+l) j)) / denom b n (t+l)

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

def matrix (u b : ℕ) (s : H → Kind) (P : Finset H) (sw sh : Bool) (d : Fin 4) : Matrix :=
  fun a c j => ∑ k : Pick u b s P,
    if counts k .one=a ∧ counts k .two=c then columns k sw sh d j else 0

theorem aggregate (u b : ℕ) (s : H → Kind) (P : Finset H) (sw sh : Bool) (d : Fin 4)
    (V : ℕ → ℕ → ℕ → ℚ) :
    contract P.card (matrix u b s P sw sh d) V =
      ∑ k : Pick u b s P, ∑ j ∈ range 13,
        (columns k sw sh d j:ℚ)*V (counts k .one) (counts k .two) j := by
  have move (f : ℕ → ℕ → ℕ → Pick u b s P → ℚ) :
      (∑ a ∈ range (P.card+1), ∑ c ∈ range (P.card+1-a), ∑ j ∈ range 13, ∑ k, f a c j k) =
        ∑ k, ∑ a ∈ range (P.card+1), ∑ c ∈ range (P.card+1-a), ∑ j ∈ range 13, f a c j k := by
    simp_rw [sum_comm (s:=range 13) (t:=univ),sum_comm (s:=range (P.card+1-_)) (t:=univ)]
    rw [sum_comm]
  unfold contract matrix
  simp_rw [Nat.cast_sum,sum_mul]
  rw [move]
  apply sum_congr rfl
  intro k _
  have bal := (conservation k).1
  have a : counts k .one ∈ range (P.card+1) := by rw [mem_range];omega
  have c : counts k .two ∈ range (P.card+1-counts k .one) := by rw [mem_range];omega
  rw [sum_eq_single_of_mem _ a,sum_eq_single_of_mem _ c]
  · simp
  · intro x _ h; simp [Ne.symm h]
  intro x _ h; simp [Ne.symm h]

theorem activeBill (u b : ℕ) (s : H → Kind) (P : Finset H) (t l : ℕ) (sw : Bool)
    (d : Fin 4) (G : CountTable) (i n : ℕ) (hn : centers s P = n) (hm : P.card=n+(t+l)) :
    activeRow u b s P t l sw d G i =
      bill b n t l (population s) G i (matrix u b s P sw (spikeH l) d) := by
  unfold bill activeRow
  rw [←hm,aggregate,sum_div]
  apply sum_congr rfl
  intro k _
  have e := perRoute k sw (spikeH l) d i (G (advance (population s) (counts k) t l)) hn hm
  refine e.trans ?_
  rw [(conservation k).2]
  simp [destCounts]

#print axioms activeBill
end
end Uniform2754.ChainActive
