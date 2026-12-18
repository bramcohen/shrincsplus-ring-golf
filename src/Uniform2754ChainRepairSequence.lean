import Uniform2754ChainRepairCross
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
def cards (q z B : ℕ) (w : Contacts.Path) (v : DrawRanks n) (S : Fin n → Finset Seed) (c : Roles n) :=
  if B=28 then ∑ r∈menu q z 28 v c.A c.ys.1,
      tailCount q z w v (sieve S (gate w 28 c.A c.ys.1 r)) c (some (final r))
  else if c.A=∅ ∧ c.ys.1=[] then tailCount q z w v S c none else 0

theorem jointMono {X : Type} {S : Fin n → Finset X} {P Q : (Fin n → X) → Prop}
    (h : ∀ x,P x → Q x) : jointCount S P ≤ jointCount S Q :=
  card_le_card fun x m => mem_filter.mpr ⟨(mem_filter.mp m).1,h _ (mem_filter.mp m).2⟩

theorem cardsBound (q z B : ℕ) (w : Contacts.Path) (v : DrawRanks n) (S : Fin n → Finset Seed)
    (c : Roles n) :
    jointCount S (fun x => c.Tests q z B v w (play ∘ x)) ≤ cards q z B w v S c := by
  unfold cards
  split
  · rename_i l
    refine le_trans ?_ (sum_le_sum (s:=menu q z 28 v c.A c.ys.1)
      fun r _ => tailPrice q z w v (sieve S (gate w 28 c.A c.ys.1 r)) c (some (final r)))
    refine splitCount S _ _ (gate w 28 c.A c.ys.1) _ ?_
    intro x h
    have b := h.first
    rw [if_pos l] at b
    obtain ⟨r,m,g,_,e⟩ := classifyBlock b.1
    refine ⟨r,m,g,?_,h.second,h.next,h.finish⟩
    intro k a
    exact (Option.some.inj a).symm.trans (e.symm.trans b.2)
  rename_i l
  split
  · refine le_trans ?_ (tailPrice q z w v S c none)
    apply jointMono
    intro x h
    exact ⟨fun _ h => by contradiction,h.second,h.next,h.finish⟩
  rename_i impossible
  apply Nat.le_of_eq
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x m
  have h := (mem_filter.mp m).2.first
  rw [if_neg l] at h
  exact impossible h

def sequenceCap (q z n B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Roles n),
    (∀ c∈R,c.support=U) →
    avg (fun v => avg (fun t =>
      (∑ c∈R,(cards q z B (goal B t) v (pool B U) c:ℚ)*c.fee q z B)/(2^46:ℚ)^n))
    ≤ C U.card * U.card.factorial

theorem sequenceCeiling {q z : ℕ} {C : ℕ → ℚ} (l : B=28 ∨ B=32) (h : sequenceCap q z n B C) :
    Plan.repairedCeiling q z n k B C := by
  apply roleCeiling l
  intro U R m
  refine le_trans ?_ (h U R m)
  apply avgMono; intro v
  apply avgMono; intro t
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (c.nonneg _ _ _)
  exact Nat.cast_le.mpr (cardsBound q z B (goal B t) v (pool B U) c)
#print axioms sequenceCeiling
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

