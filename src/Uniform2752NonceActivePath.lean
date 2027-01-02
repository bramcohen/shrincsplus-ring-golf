import Uniform2752NonceActiveRead
import Uniform2752NonceLeafVector

/-! Transport individual live ranks from the original visit addresses. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')


variable {p : P} {H G : Ring → Word} {v u : Tuple p}
    {visit : Ring → Prop} {exam : Nonces p → Prop}

def TrailVisits (p : P) (H : Ring → Word) (visit : Ring → Prop)
    (r : Fin 2) (s : Fin 256) (a : Alphabet) :=
  ∀ i, i < 7 → visit (stepPort p r s i (eval H (trail p r s i) a))

def QuarterVisits (H : Ring → Word) (v : Tuple p) (visit : Ring → Prop)
    (exam : Nonces p → Prop) (j : Nonces p) :=
  exam j ∧ TrailVisits p H visit 1 (siteIndex p j.1) (project (v j))

def RankVisits (H : Ring → Word) (v : Tuple p) (visit : Ring → Prop)
    (exam : Nonces p → Prop) (o : Owner p) (t : Fin 6) (i : Rank p t) :=
  if h : t.val < 2 then
    (∀ b, QuarterVisits H v visit exam (branchCell o h i b)) ∧
    visit (pairRead o H v h i) ∧
    TrailVisits p H visit 0 (halfSite (hs o t h)) (project (H (pairRead o H v h i)))
  else QuarterVisits H v visit exam (cell o (Nat.le_of_not_lt h) i)

variable (middle : ∀ r, visit r → G r = H r) (first : ∀ j, exam j → u j = v j)
include middle in
theorem visitedTrail {r : Fin 2} {s : Fin 256} {a : Alphabet}
    (seen : TrailVisits p H visit r s a) (n : ℕ) (hn : n ≤ 7) :
    eval G (trail p r s n) a = eval H (trail p r s n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change project (G (stepPort p r s n (eval G (trail p r s n) a))) =
      project (H (stepPort p r s n (eval H (trail p r s n) a)))
    rw [ih (by omega),middle _ (seen n hn)]

include middle first in
theorem visitedQuarter {j : Nonces p} (seen : QuarterVisits H v visit exam j)
    (n : ℕ) (hn : n ≤ 7) :
    eval G (trail p 1 (siteIndex p j.1) n) (project (u j)) =
      eval H (trail p 1 (siteIndex p j.1) n) (project (v j)) := by
  rw [first j seen.1]
  exact visitedTrail middle seen.2 n hn

include middle first in
theorem visitedRank {o : Owner p} {t : Fin 6} {i : Rank p t}
    (seen : RankVisits H v visit exam o t i) (d : Fin 8) :
    labels p G u o t d i = labels p H v o t d i := by
  unfold RankVisits at seen
  unfold labels
  by_cases h : t.val < 2
  · rw [dif_pos h] at seen
    rw [dif_pos h,dif_pos h]
    have same (b : Bool) : endValue o G u h i b = endValue o H v h i b :=
      visitedQuarter middle first (seen.1 b) 7 le_rfl
    have eq : pairRead o G u h i = pairRead o H v h i := by
      unfold pairRead
      rw [same,same]
    unfold hValue
    rw [eq,middle _ seen.2.1]
    exact visitedTrail middle seen.2.2 d.val (by omega)
  · rw [dif_neg h] at seen
    rw [dif_neg h,dif_neg h]
    exact visitedQuarter middle first seen d.val (by omega)

#print axioms visitedTrail
#print axioms visitedQuarter
#print axioms visitedRank

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
