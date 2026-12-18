import Uniform2754ChainRepairOrders
import Uniform2754ChainRepairMasks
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

variable {A U K : Finset (Fin n)} {q z : ℕ} {E O : ℕ → ℕ → ℚ}
    {Y : Wide.Repair.Offer (Fin n)} {r : Fin n → Run}

abbrev Ask := ℕ → ℕ → ℕ → Finset (Fin 4) → ℚ
abbrev Supply := ℕ → ℕ → ℕ → ℚ

def holesFor (m : Finset (Fin 4)) := ([0,1,2,3] : List (Fin 4)).filter fun d => decide (d∈m)

theorem forHoles (s : ℕ) (v : DrawRanks n) (A : Finset (Fin n)) (r : Fin n → Run) :
    holesFor (holes s v A r).toFinset = holes s v A r := by
  unfold holesFor holes
  apply List.filter_congr
  intro d m
  simp only [List.mem_toFinset,List.mem_filter,m,true_and,decide_eq_true_eq]

def tender (q z s N k : ℕ) (A : Finset (Fin n)) (m : Finset (Fin 4))
    (E : ℕ → ℕ → ℚ) (Y : Wide.Repair.Offer (Fin n)) :=
  if Wide.Repair.schedule s q z (holesFor m) A Y then
    backstop s A.card k N Y E * Wide.Repair.quote s q z A.card Y
  else 0

def acceptsAsks (q z n s : ℕ) (E : ℕ → ℕ → ℚ) (P : Ask) :=
  ∀ U A : Finset (Fin n), A⊆U → ∀ k≤A.card, ∀ m,∀ D : Finset (Wide.Repair.Offer (Fin n)),
    (∀ Y∈D,marksOf Y⊆U) → (∑ Y∈D,tender q z s U.card k A m E Y) ≤ P U.card A.card k m

def incomingRuns (A K : Finset (Fin n)) := (traces A).filter fun r => first r=K

def proposal (s N : ℕ) (A K : Finset (Fin n)) (P : Ask) :=
  avg (fun v => ∑ r∈incomingRuns A K,
    shares A r * P N A.card (final r).card (holes s v A r).toFinset)

def acceptsRuns (n s : ℕ) (P : Ask) (G : Supply) :=
  ∀ U A K : Finset (Fin n),K⊆A → A⊆U → proposal s U.card A K P ≤ G U.card K.card (A.card-K.card)

theorem tenderPrice (q z s N : ℕ) (A K : Finset (Fin n))
    (E : ℕ → ℕ → ℚ) (Y : Wide.Repair.Offer (Fin n)) :
    docketPrice q z s N K E (A,Y) = avg (fun v => ∑ r∈incomingRuns A K,
      shares A r * tender q z s N (final r).card A (holes s v A r).toFinset E Y) := by
  have scale {I : Type} [Fintype I] (f : I → ℚ) (d : ℚ) :
      avg f * d=avg (fun a => f a * d) := by rw [avg,avg,←sum_mul];ring
  rw [docketPrice,scale]
  apply congrArg avg
  funext v
  simp only [runMenu,menu,incomingRuns,filter_filter,sum_mul,sum_filter,tender,forHoles]
  apply sum_congr rfl
  intro r _
  by_cases b : first r=K
  · subst K
    simp [mul_assoc]
  have p : ¬(∀ k,some K=some k → k=first r) := fun h => b (h K rfl).symm
  simp [b,p,Ne.symm b]

theorem tenderBound {P : Ask} (p : acceptsAsks q z n s E P)
    (D : Finset (Wide.Repair.Offer (Fin n))) (a : A⊆U) (u : ∀ Y∈D,marksOf Y⊆U) :
    (∑ Y∈D,docketPrice q z s U.card K E (A,Y)) ≤ proposal s U.card A K P := by
  simp_rw [tenderPrice]
  rw [←avgLinear D (fun Y v => ∑ r∈incomingRuns A K,
    shares A r * tender q z s U.card (final r).card A (holes s v A r).toFinset E Y)]
  apply avgMono
  intro v
  rw [sum_comm]
  apply sum_le_sum
  intro r m
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (p U A a _ (card_le_card (bothTraced (mem_filter.mp m).1).2)
    _ D u) (sharesNN A r)
#print axioms tenderBound
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

