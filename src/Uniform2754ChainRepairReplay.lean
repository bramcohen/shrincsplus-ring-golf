import Uniform2754ChainRepairTrace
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

namespace Coins

theorem paid {ys : List Bool} {a : Tape} (h : exposes ys a ≠ 0) : exposes ys a = 1 := by
  unfold exposes
  apply prod_eq_one
  intro i hi
  by_cases m : i.val < ys.length
  · have t : i.val<ys.reverse.length := by simpa
    have g := forced h i.val t i.isLt
    rw [if_pos m,List.getElem?_eq_getElem t,Option.getD_some,Masks.ind,if_pos g.symm]
  exact if_neg m

theorem scored {U : Finset (Fin n)} {s : Shape n} {r : Draw n}
    (h : score U s r ≠ 0) : score U s r = 1 := by
  rw [score,paid (seen h).1,one_mul]
  refine prod_eq_one fun i _ => ?_
  split
  · rename_i m
    exact paid ((seen h).2 i m)
  rfl

def live (U : Finset (Fin n)) (W : Finset (Plan.Key n)) (r : Draw n) :=
  W.filter fun e => score U e.2.1 r ≠ 0

theorem replay {U : Finset (Fin n)} {W : Finset (Plan.Key n)} {q z : ℕ} {v : DrawRanks n}
    (valid : ∀ e∈W,Plan.realizedRow q z B k U v e) :
    (∑ e∈W,e.2.2 * Plan.cost U e.2.1) =
      avg (fun r => ∑ e∈live U W r,e.2.2) := by
  have eq (r : Draw n) : (∑ e∈live U W r,e.2.2) = ∑ e∈W, e.2.2 * score U e.2.1 r := by
    rw [live,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · rename_i h
      rw [scored h,mul_one]
    rename_i h
    rw [not_ne_iff.mp h,mul_zero]
  simp_rw [eq]
  unfold avg
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨t,g⟩ := length (valid i hi)
  have ex := exactCost U i.2.1 (by omega) (fun j hj => by have hh := g j hj;omega)
  unfold avg at ex
  rw [←mul_sum,mul_div_assoc,ex]

def sufficient (q z n : ℕ) (k : Fin 3) (B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ W : DrawRanks n → Draw n → Finset (Plan.Key n),
    (∀ v r,∀ e∈W v r,Plan.realizedRow q z B k U v e ∧ score U e.2.1 r = 1) →
    (∀ v r,Set.InjOn address (W v r : Set (Plan.Key n))) →
    avg (fun v => avg (fun r => ∑ e∈W v r,e.2.2)) ≤ C U.card * U.card.factorial

theorem close {q z : ℕ} {C : ℕ → ℚ} (h : sufficient q z n k B C) :
    Plan.repairedCeiling q z n k B C := by
  intro U W valid uniq
  have eq (v) := replay (valid v)
  simp_rw [eq]
  refine h U (fun v => live U (W v)) ?_ ?_
  · intro v r e m
    obtain ⟨p,q⟩ := mem_filter.mp m
    exact ⟨valid v e p,scored q⟩
  intro v r i hi j hj e
  exact noDouble (valid v) (uniq v) r (mem_filter.mp hi) (mem_filter.mp hj) e
#print axioms close
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

