import Uniform2754ChainRepairFiber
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
variable {q z : ℕ} {U : Finset (Fin n)} {v : DrawRanks n} {r : Draw n}
open Timing

def roster (B : ℕ) (r : Draw n) (e : Plan.Key n) :=
  (e.1,fun i => (Timing.stage B e.1 i (B+(e.2.1.2 i).lag),start B (r.2 i) (e.2.1.2 i)))

theorem distinct {W : Finset (Plan.Key n)} (l : B=28 ∨ B=32)
    (valid : ∀ e∈W, Plan.realizedRow q z B k U v e ∧ score U e.2.1 r = 1)
    (uniq : Set.InjOn address (W : Set (Plan.Key n))) :
    Set.InjOn (roster B r) (W : Set (Plan.Key n)) := by
  intro c hc d hd eq
  have tt := congrArg Prod.fst eq
  change c.1=d.1 at tt
  have p := congrArg Prod.snd eq
  apply uniq hc hd
  refine Prod.ext tt ?_
  funext i
  change ((c.2.1.2 i).lag,(c.2.1.2 i).offset)=((d.2.1.2 i).lag,(d.2.1.2 i).offset)
  obtain ⟨⟨x,b,_,_,_,h,_,_,_,y,z,g⟩,t⟩ := valid c hc
  obtain ⟨⟨x',b',_,_,_,h',_,_,_,y',z',g'⟩,t'⟩ := valid d hd
  by_cases w : i∈U
  · have a := seen (ne_zero_of_eq_one t)
    have a' := seen (ne_zero_of_eq_one t')
    have u := (z i w).2
    have u' := (z' i w).2
    have l := congrFun p i
    have p1 := congrArg Prod.fst l
    have p2 := congrArg Prod.snd l
    change Timing.stage B c.1 i (B+(c.2.1.2 i).lag)=Timing.stage B d.1 i (B+(d.2.1.2 i).lag) at p1
    rw [tt] at p1 h u
    exact identify (r:=r) (by assumption) h u (a.2 i w) (y ▸ a.1)
      h' u' (a'.2 i w) (y' ▸ a'.1) p1 p2
  rw [g i w,g' i w]

def needed (q z n : ℕ) (k : Fin 3) (B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ W : DrawRanks n → Draw n → Finset (Plan.Key n),
    (∀ v r,∀ e∈W v r,Plan.realizedRow q z B k U v e ∧ score U e.2.1 r = 1) →
    (∀ v r,Set.InjOn (roster B r) (W v r : Set (Plan.Key n))) →
    avg (fun v => avg (fun r => ∑ e∈W v r,Plan.ticketFee q z B U e)) ≤ C U.card * U.card.factorial

theorem reduces {C : ℕ → ℚ} (l : B=28 ∨ B=32) (h : needed q z n k B C) :
    Plan.repairedCeiling q z n k B C := by
  apply close
  intro U W valid uniq
  refine le_trans (le_of_eq ?_) (h U W valid (fun v r => distinct l (valid v r) (uniq v r)))
  refine congrArg avg ?_
  funext v
  refine congrArg avg ?_
  funext r
  exact sum_congr rfl fun e he => Plan.ticketEq l (valid v r e he).1
#print axioms reduces
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

