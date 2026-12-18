import Uniform2754ChainRepairStageCap
import Uniform2754ChainRepairWeave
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
abbrev EndQuote (n : ℕ) := (Fin n → Finset Seed) → Finset (Fin n) → ℚ

def both (q z B : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n)
    (S : Fin n → Finset Seed) (f : EndQuote n) :=
  if B=28 then sumGate q z B 28 v t S c.A c.ys.1 none (fun D j =>
     sumGate q z B 32 v t D c.D c.ys.2 (some j) f)
  else if c.A=∅ ∧ c.ys.1=[] then sumGate q z B 32 v t S c.D c.ys.2 none f else 0

theorem bothMono {q z B : ℕ} {v : DrawRanks n} {t : Tape} {c : Roles n}
    {S : Fin n → Finset Seed} {f g : EndQuote n} (h : ∀ D j,f D j ≤ g D j) :
    both q z B v t c S f ≤ both q z B v t c S g := by
  unfold both sumGate
  split
  · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _ _
  split
  · exact sum_le_sum fun _ _ => h _ _
  exact le_rfl

theorem gateAverage {I : Type} [Fintype I] (f : I → EndQuote n) (q z B s : ℕ)
    (v : DrawRanks n) (t : Tape) (S : Fin n → Finset Seed) (A : Finset (Fin n))
    (Y : Wide.Repair.Offer (Fin n)) (K : Option (Finset (Fin n))) :
    avg (fun i => sumGate q z B s v t S A Y K (f i)) =
    sumGate q z B s v t S A Y K (fun D j => avg (fun i => f i D j)) := by
  unfold sumGate
  exact avgLinear _ (fun r i => f i (sieve S (gate (goal B t) s A Y r)) (final r))

theorem bothAverage {I : Type} [Fintype I] (f : I → EndQuote n) (q z B : ℕ)
    (v : DrawRanks n) (t : Tape) (c : Roles n) (S : Fin n → Finset Seed) :
    avg (fun i => both q z B v t c S (f i)) =
      both q z B v t c S (fun D j => avg (fun i => f i D j)) := by
  unfold both
  by_cases l : B=28
  · simp only [if_pos l]
    rw [gateAverage (fun i D j => sumGate q z B 32 v t D c.D c.ys.2 (some j) (f i))]
    simp only [gateAverage f]
  simp only [if_neg l]
  split
  · exact gateAverage f _ _ _ _ _ _ _ _ _ _
  simp [avg]

theorem bothSwitch {T : Finset (Fin n)} (R : Paired.Ranks ↥T)
    (q z B : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n) (S : Fin n → Finset Seed)
    (f : EndQuote n) :
    both q z B (switchRanks T v R) t c S f = both q z B v t c S f := by
  simp only [both,sumGate,menuSame (s:=28) _ _ _ _ (by decide),
    menuSame (s:=32) _ _ _ _ (by decide)]
#print axioms bothAverage
#print axioms bothSwitch
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

