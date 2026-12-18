import Uniform2754ChainRepairReceipt
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 580000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Fees
attribute [local irreducible] lines
abbrev Rates := Fin 4 → ℕ → ℕ → ℕ → ℚ

def unit (j i : ℕ) : ℚ := if i=j then 1 else 0

theorem evolveOn (s : ℕ) (x : List Wide.Ticket) (f g : ℕ → ℚ)
    (e : ∀ i≤x.length, f i=g i) : evolve s x f=evolve s x g := by
  induction x generalizing f g with
  | nil => exact e 0 le_rfl
  | cons t x ih =>
    rw [evolve,evolve]
    refine ih _ _ fun i h => ?_
    simp only [List.length_cons] at e
    rw [e i (by omega),e (i+1) (by omega)]

theorem expand (s : ℕ) (x : List Wide.Ticket) (f : ℕ → ℚ) :
    evolve s x f = ∑ i∈range (x.length+1),evolve s x (unit i) * f i := by
  have h := evolveSum s x (range (x.length+1)) (fun i j => f i * unit i j)
  simp only [evolveScale] at h
  apply Eq.trans _ (h.trans (sum_congr rfl fun i _ => mul_comm _ _))
  apply evolveOn
  intro i le
  simp [unit,mul_ite,mem_range,show i<x.length+1 by omega]

def localCost (s : ℕ) (d : Fin 4) (g t i : ℕ) :=
  ∑ x∈lines s d g, if x.length=t then
    tariffRow (Wide.Repair.cut s d) g x * evolve s x (unit i) else 0

theorem localNN (s : ℕ) (d : Fin 4) (g t i : ℕ) : 0≤localCost s d g t i := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact mul_nonneg (tariffPos _ _ _) (evolvePos _ _ (by intro j;simp [unit];split <;> norm_num))
  exact le_rfl

theorem linesLength (s : ℕ) (d : Fin 4) (g : ℕ) (x : List Wide.Ticket)
    (h : x∈lines s d g) : x.length≤2 := by
  simp only [lines,mem_filter,mem_insert,mem_union,mem_image] at h
  rcases h.1 with rfl | (⟨t,_,rfl⟩ | ⟨t,_,rfl⟩) <;> simp

theorem six (s : ℕ) (d : Fin 4) (g : ℕ) (f : TicketTail) :
    (∑ x∈lines s d g,tariffRow (Wide.Repair.cut s d) g x * evolve s x (f x.length)) =
      ∑ t∈range 3,∑ i∈range (t+1),localCost s d g t i*f t i := by
  simp only [localCost,sum_mul]
  conv_rhs => enter [2,t];rw [sum_comm]
  rw [sum_comm (s:=range 3)]
  refine sum_congr rfl fun x m => ?_
  have hh : x.length∈range 3 := mem_range.mpr (Nat.lt_succ_of_le (linesLength s d g x m))
  rw [sum_eq_single_of_mem x.length hh]
  · rw [expand,mul_sum]
    simp [mul_assoc]
  intro t _ ne
  simp [Ne.symm ne]
#print axioms six
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

