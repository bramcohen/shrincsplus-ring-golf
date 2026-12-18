import Uniform2754OrdinaryHistoryProbePickBandsMaskProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def powers (u : ℕ) (b : Fin 11) (n : ℚ) (a : Fin (radix b.val)) (x : Masks.Mask)
    (k total t : ℕ) :=
  row .centered u False False n b a x ^ k *
    row .pending u True False n b a x ^ (total-t) *
    row .pending u True True n b a x ^ t

theorem unitPowers (u : ℕ) (b : Fin 11) (n : ℚ) (a : Fin (radix b.val)) (x : Masks.Mask)
    (S : Finset H) (sub : S ⊆ eligible b.val g) :
    (∏ j,row (g j) u (j∈S) (j∈layer b.val 2 g) n b a x) =
      powers u b n a x (live g).card S.card (S ∩ layer b.val 2 g).card := by
  let T := S ∩ layer b.val 2 g
  have ts : T ⊆ S := inter_subset_left
  have off (j : H) (hj : j ∈ S) : j ∉ live g := by
    have frame {i : ℕ} (h : j ∈ layer b.val i g) : j ∉ live g := by
      unfold layer at h
      split at h
      · exact fun v => disjoint_left.mp (separate g _) v h
      exact (notMem_empty _ h).elim
    rcases mem_union.mp (sub hj) with z|p
    · exact frame z
    rcases mem_union.mp p with z|p
    · exact frame z
    intro v
    exact (mem_sdiff.mp p).2 (mem_union_left _ (mem_union_left _ (mem_union_left _ v)))
  have prod (U : Finset H) (z : Series8) :
      z^U.card = ∏ j,if j∈U then z else 1 := by
    rw [← prod_filter,show univ.filter (fun j => j ∈ U)=U by ext; simp,prod_const]
  change _ = powers u b n a x (live g).card S.card T.card
  unfold powers
  rw [←card_sdiff_of_subset ts,prod (live g),prod (S \ T),prod T,←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases c : j ∈ live g
  · have no : j ∉ S := fun p => off j p c
    have on : (g j).live = Status.centered.live := (mem_filter.mp c).2
    simp only [if_pos c,if_neg (fun p : j ∈ S \ T => no (mem_sdiff.mp p).1),
      if_neg (fun p : j ∈ T => no (ts p)),mul_one]
    rw [show (j∈S) = False from eq_false no]
    exact rowEq _ .centered on u False _ False (fun f => f.elim) .. 
  have inactive : (g j).live=false := Bool.eq_false_iff.mpr
    (fun y => c (mem_filter.mpr ⟨mem_univ _,y⟩))
  rw [if_neg c,one_mul]
  by_cases member : j ∈ S
  · by_cases recent : j ∈ layer b.val 2 g
    · have t : j ∈ T := mem_inter.mpr ⟨member,recent⟩
      rw [if_pos t,if_neg (fun p : j ∈ S \ T => (mem_sdiff.mp p).2 t),one_mul,
        show (j∈S)=True from eq_true member,show (j ∈ layer b.val 2 g)=True from eq_true recent]
      exact rowEq _ .pending inactive u _ _ _ (fun _ => Iff.rfl) ..
    have nt : j ∉ T := fun h => recent (mem_inter.mp h).2
    rw [if_neg nt,if_pos (mem_sdiff.mpr ⟨member,nt⟩),mul_one,
      show (j∈S)=True from eq_true member,show (j ∈ layer b.val 2 g)=False from eq_false recent]
    exact rowEq _ .pending inactive u _ _ _ (fun _ => Iff.rfl) ..
  rw [if_neg (fun p : j ∈ T => member (ts p)),
    if_neg (fun p : j ∈ S \ T => member (mem_sdiff.mp p).1),one_mul,
    show (j∈S)=False from eq_false member,idleLine _ inactive]

#print axioms unitPowers
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
