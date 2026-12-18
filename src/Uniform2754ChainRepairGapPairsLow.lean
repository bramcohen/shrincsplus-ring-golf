import Uniform2754ChainRepairGapPairsMass
import Uniform2754ChainRepairGapPairsRate
import Uniform2754ChainRepairGapExactRare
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


namespace Grouped
open GapEdges
variable {j : ℕ} {I J : Type} [DecidableEq J]
    {S : Finset I} {L : I → Instance n j} {H : Finset J}
    {v : J → Fin n → ℚ} {m : J → ℚ} {link : I → J}

theorem pairedInputs {a : Shape} (same : agrees S L a) {w : Finset Spot}
    (ident : ∀ t∈S,GapEdges.seen (L t).listed=w)
    (s : Finset Spot) (sub : s ⊆ slotsHere a.g a.h) :
    (∑ i∈S,(L i).mult*(L i).d.mass s) ≤
      SheetMass.expand (raised S L s.card) (SheetMass.slotRate a.y) (GapEdges.survivors a.marks w) s := by
  unfold raised
  rw [←SheetMass.gather S
    (fun i => SheetMass.shifted s.card (code (L i).listed).degree (unused (L i).listed).card)
    (fun i => (L i).mult*(L i).d.prior)]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨g,h,y,l⟩ := same i hi
  rw [mul_assoc,←y,←l,←ident _ hi]
  exact mul_le_mul_of_nonneg_left ((L i).d.pairedMass (by rw [g,h];exact sub)) (L i).nn

theorem Prefix.pairedLow (e : Prefix S L H v m link) {a : Shape} (same : agrees S L a)
    {w : Finset Spot} (ident : ∀ t∈S,GapEdges.seen (L t).listed=w)
    {M : ℕ → ℚ} {C : ℚ} (nc : 0 ≤ C) (nn : ∀ h,0 ≤ M h)
    (roll : ∀ b, RawGroups.rollup H v m b ≤ C*M b)
    (s : Finset Spot) (sub : s ⊆ slotsHere a.g a.h)
    (B : Spot → ℚ) (b : ∀ u,0 ≤ B u)
    (sites : ∀ u∈a.marks,(∑ z∈s,SheetMass.slotRate a.y u z) ≤ B u) :
    (∑ i∈S,(L i).mult*(L i).d.mass s) ≤
      C * SheetMass.reuse B (pairRate a w s.card M) (GapEdges.survivors a.marks w) s.card := by
  have scale (l : List Spot) (r : ℕ) :
      SheetMass.reuse B (fun b => C * pairRate a w s.card M b) l r =
        C * SheetMass.reuse B (pairRate a w s.card M) l r := by
    induction l generalizing r with
    | nil => rfl
    | cons u l ih =>
      rw [SheetMass.reuse,SheetMass.reuse,ih,ih,mul_add,mul_left_comm (if r=0 then 0 else B u)]
  rw [←scale]
  exact (pairedInputs same ident s sub).trans (SheetMass.reuseBound b
    (fun _ => mul_nonneg nc (pairRateNN _ _ _ nn _)) _ _
    (fun u h => sites u (List.mem_filter.mp h).1)
    (fun _ _ => e.matchRate same ident nc nn roll _ _))

theorem Prefix.pairedRare (e : Prefix S L H v m link) {a : Shape} (same : agrees S L a)
    {w : Finset Spot} (ident : ∀ t∈S,GapEdges.seen (L t).listed=w)
    {M : ℕ → ℚ} {C : ℚ} (nc : 0 ≤ C) (nn : ∀ h,0 ≤ M h)
    (roll : ∀ b,RawGroups.rollup H v m b ≤ C*M b)
    (R : ℕ) {p : ℚ} (np : 0 ≤ p)
    (other : ∀ t∈S,(L t).d.residualPrice R ≤
      (L t).d.prior * (∏ i,(L t).d.uplift i) * p) :
    (∑ t∈S,(L t).mult*(L t).d.residualPrice R) ≤
      C * (pairRate a w 0 M 0 * (penalty a * p)) := by
  have P := e.matchRate same ident nc nn roll 0 0
  simp only [raised,SheetMass.shifted,Nat.zero_le,if_true,SheetMass.freshCount,
    Nat.descFactorial_zero,Nat.cast_one,pow_zero,mul_one] at P
  rw [←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right P (mul_nonneg (by unfold penalty;positivity) np))
  rw [sum_mul]
  refine sum_le_sum fun t ht => ?_
  have c : (∏ i,(L t).d.uplift i) ≤ penalty a := by
    unfold penalty
    rw [←(same t ht).2.1,←(same t ht).2.2.2]
    exact (L t).d.upliftAll
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((other t ht).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c np)
      (L t).d.priorNN)) (L t).nn
#print axioms Prefix.pairedLow
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

