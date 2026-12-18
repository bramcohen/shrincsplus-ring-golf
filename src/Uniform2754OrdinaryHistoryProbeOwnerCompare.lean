import Uniform2754OrdinaryHistoryProbeOwnerExpansion
import Uniform2754OrdinaryHistoryProbeOwnerJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Signed

abbrev Cost := ℚ × ℚ
def Covers (x : Cost) (a : ℚ × Cost) :=
  0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 0 ≤ a.1 ∧
    x.1 ≤ a.1*a.2.1 ∧ x.2 ≤ a.1*a.2.2

theorem commute {L R : List Cost} (h : L.Perm R) (f : ℕ → ℚ) (i : ℕ) :
    mix L f i = mix R f i := by
  induction h generalizing i with
  | nil => rfl
  | cons x _ ih => rw [mix,mix,ih,ih]
  | swap x y l => simp only [mix];ring
  | trans _ _ ih jh => exact (ih i).trans (jh i)

theorem compare {L : List Cost} {K : List (ℚ × Cost)} (h : List.Forall₂ Covers L K)
    {f : ℕ → ℚ} (lo : ∀ i,0 ≤ f i) (i : ℕ) :
    0 ≤ mix L f i ∧ mix L f i ≤ (K.map Prod.fst).prod * mix (K.map Prod.snd) f i := by
  induction h generalizing i with
  | nil => simp [mix,lo]
  | @cons a b L K h _ ih =>
    obtain ⟨l,u,_,p,q⟩ := h
    have x := ih i
    have y := ih (i+1)
    rw [mix,List.map_cons,List.map_cons,List.prod_cons,mix]
    constructor
    · exact add_nonneg (mul_nonneg l x.1) (mul_nonneg u y.1)
    refine (add_le_add (mul_le_mul p x.2 x.1 (l.trans p))
      (mul_le_mul q y.2 y.1 (u.trans q))).trans_eq ?_
    ring

theorem cap {L R : List Cost} {K : List (ℚ × Cost)} (h : List.Forall₂ Covers L K)
    (order : (K.map Prod.snd).Perm R) {f : ℕ → ℚ} (lo : ∀ i,0 ≤ f i) (i : ℕ) :
    mix L f i ≤ (K.map Prod.fst).prod * mix R f i := by
  rw [←commute order]
  exact (compare h lo i).2

#print axioms cap
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
