import Uniform2754ChainRepairLaneSum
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
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

theorem liveStart (m : r∈incomingRuns A K) :
    started (fun i : ↥A => r i.val) ↔ K.Nonempty := by
  obtain ⟨z,rfl⟩ := mem_filter.mp m
  constructor
  · rintro ⟨i,j,o⟩
    refine ⟨i.val,firstTrue.mpr ?_⟩
    change r i.val=.initial j at o
    rw [o]
    cases j <;> simp [Run.atSlot,Reentry.Event.central]
  rintro ⟨i,g⟩
  refine ⟨⟨i,(bothTraced z).1 g⟩,?_⟩
  have e := firstTrue.mp g
  change ∃ j,r i=.initial j
  cases t : r i <;> rw [t] at e <;> simp [Run.atSlot,Reentry.Event.central] at e ⊢
  all_goals split_ifs at e <;> simp [Reentry.Event.central] at e <;> omega

def tolls (P : Ask) (N k d : ℕ) : StatePrice :=
  fun j m => _root_.Uniform2754.Transition.charge m (0<k) (P N (k+d) j)

def byCount (P : Ask) (N k d : ℕ) :=
  many byVisits (tolls P N k d) k d 0 univ

theorem legacy (g : s=28 ∨ s=32) (P : Ask) (N : ℕ) (h : K⊆A) :
    proposal s N A K P ≤ byCount P N K.card (A.card-K.card) := by
  have eq : byCount P N K.card (A.card-K.card)=
      directSum A K (tolls P N K.card (A.card-K.card)) := by
    rw [counted h,byCount,_root_.Uniform2754.Transition.allCounts]
  rw [eq,←avgConst (A:=DrawRanks n) (directSum _ _ _)]
  apply avgMono
  intro v
  apply sum_le_sum
  intro r m
  have e := maskPrice s v A r g (P N A.card (final r).card)
  rw [propext (liveStart m),←card_pos] at e
  unfold tolls
  rw [Nat.add_sub_of_le (card_le_card h)]
  exact mul_le_mul_of_nonneg_left e (sharesNN _ _)

theorem either (g : s=28 ∨ s=32) (P : Ask) (G : Supply) (c : ℕ)
    (heavy : ∀ N≤n,∀ k d,k+d≤N → c≤k+d → byCount P N k d ≤ G N k d)
    (light : ∀ U A K : Finset (Fin n),K⊆A → A⊆U → A.card<c →
      proposal s U.card A K P ≤ G U.card K.card (A.card-K.card)) :
    acceptsRuns n s P G := by
  intro U A K h a
  by_cases e : A.card<c
  · exact light U A K h a e
  refine (legacy g _ _ h).trans (heavy _ (by simpa using card_le_univ U) _ _ ?_ ?_)
  · rw [Nat.add_sub_of_le (card_le_card h)];exact card_le_card a
  rw [Nat.add_sub_of_le (card_le_card h)]
  omega
#print axioms either
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

