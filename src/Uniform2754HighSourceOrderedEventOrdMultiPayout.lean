import Uniform2754HighSourceOrderedEventOrdMultiOrder
import Uniform2754HighSourceOrderedEventOrdIncreasingBlock

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)

def collected (l : List (Res × Bool)) : Res :=
  fun i => paid i || l.any (fun o => o.1 i)

def companions (l : List (Res × Bool)) : ℕ := (l.map (fun o => o.2.toNat)).sum

def groupPay (l : List (Res × Bool)) : ℚ :=
  (∏ i, if collected paid l i then (1 : ℚ) else fee i) * tail (min 16 (n + companions l))

theorem collected_cons (l r : List (Res × Bool)) (o : Res × Bool) (i : Fin 4) :
    collected paid (l ++ o :: r) i = (collected paid (l ++ r) i || o.1 i) := by
  simp only [collected,List.any_append,List.any_cons]
  generalize l.any (fun x => x.1 i) = u
  generalize r.any (fun x => x.1 i) = v
  cases paid i <;> cases u <;> cases v <;> cases o.1 i <;> rfl

theorem group_slice (l r : List (Res × Bool)) (o : Res × Bool) :
    groupPay paid fee tail n (l ++ o :: r) =
      jointPay (collected paid (l ++ r)) fee tail (n + companions (l ++ r)) o.1 o.2 := by
  have e : n + companions (l ++ o :: r) = n + companions (l ++ r) + o.2.toNat := by
    simp only [companions,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  simp only [groupPay,collected_cons,e,jointPay]

#print axioms group_slice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
