import Uniform2754ChainRepairSheet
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

variable {E O : ℕ → ℕ → ℚ} {q z : ℕ} {C : ℕ → ℚ}

theorem Sheet.incoming (x : Sheet n) (v : DrawRanks n) :
    x.playLine s q z none E v =
      ∑ K∈x.support.powerset,x.playLine s q z (some K) E v := by
  have sub : ∀ r∈menu q z s v x.A x.Y,first r ∈ x.support.powerset := by
    intro r m
    rw [mem_powerset]
    intro i k
    refine mem_union_right _ (mem_union_left _ ((traced (mem_filter.mp m).1).2.mp ?_))
    intro d
    have a := firstTrue.mp k
    rw [d] at a
    contradiction
  simp only [playLine,reduceCtorEq,IsEmpty.forall_iff,implies_true,filter_true,Option.some.injEq,
    forall_eq']
  rw [←sum_fiberwise_of_maps_to sub]
  simp only [eq_comm]

theorem Sheet.each (x : Sheet n) :
    x.fare s q z none E=∑ K∈x.support.powerset,x.fare s q z (some K) E := by
  unfold fare
  rw [←sum_mul,←avgLinear _ (fun K => x.playLine s q z (some K) E)]
  exact congrArg (· * _) (congrArg avg (funext x.incoming))

def allocate (O : ℕ → ℕ → ℚ) (N : ℕ) :=
  ∑ i∈range (N+1),(N.choose i : ℚ) * O i (N-i)

theorem book (U : Finset (Fin n)) :
    (∑ K∈U.powerset,terminalFee U K O) = allocate O U.card := by
  rw [sum_powerset,allocate]
  apply sum_congr rfl
  intro i _
  calc
   _ = ∑ _K∈U.powersetCard i,O i (U.card-i) := by
    apply sum_congr rfl
    intro K h
    obtain ⟨a,b⟩ := mem_powersetCard.mp h
    rw [terminalFee,if_pos a,b]
   _ = _ := by rw [sum_const,card_powersetCard,nsmul_eq_mul]

theorem fixedStart (f : fixed q z n s E O)
    (c : ∀ i≤n,allocate O i≤C i * i.factorial) : looseStart q z n s E C := by
  intro U R h
  have eq (x : Sheet n) (m : x∈R) :
      x.fare s q z none E=∑ K∈U.powerset,x.fare s q z (some K) E := by
    rw [x.each,h x m]
  rw [sum_congr rfl eq,sum_comm]
  specialize c U.card (by simpa using card_le_univ U)
  rw [←book U] at c
  exact (sum_le_sum (fun K _ => f U K R h)).trans c
#print axioms fixedStart
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

