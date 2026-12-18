import Uniform2754OrdinaryHistoryProbePickBandsPowers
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


def evalPowers (u : ℕ) (b : Fin 11) (m : Mask) (n : ℚ)
    (k total t : ℕ) (F : ℕ → ℚ) :=
  avg fun a => ∑ x : Masks.Mask,orientation m x *
    evaluateLine F (powers u b n a x k total t)

def mixed (u : ℕ) (b : Fin 11) (m : Mask)
    (k total t : ℕ) (F : ℕ → ℚ) :=
  (evalPowers u b m 0 k total t F + evalPowers u b m 2 k total t F)/2

theorem powersEval (u : ℕ) (b : Fin 11) (m : Mask)
    (S : Finset H) (sub : S ⊆ eligible b.val g) (n : ℚ) (F : ℕ → ℚ) :
    maskProduct g u b m S n F =
      evalPowers u b m n (live g).card S.card (S ∩ layer b.val 2 g).card F := by
  unfold maskProduct evalPowers
  apply congrArg avg
  funext a
  exact sum_congr rfl fun x _ => congrArg (fun p => orientation m x * evaluateLine F p)
    (unitPowers u b n a x S sub)

theorem sliceValue (u : ℕ) (b : Fin 11) (m : Mask)
    (S : Finset H) (sub : S ⊆ eligible b.val g) (F : ℕ → ℚ) :
    slice g u b m S F =
      mixed u b m (live g).card S.card (S ∩ layer b.val 2 g).card F := by
  rw [sliceEq u b m S sub,powersEval u b m S sub,powersEval u b m S sub,mixed]

def counted (u : ℕ) (b : Fin 11) (m : Mask) (k live two three remaining : ℕ)
    (V : ℕ → ℕ → ℕ → ℚ) :=
  estimate two three remaining (max 1 (4096*startRate u b.val)) (fun n t =>
    if n < k then max 0 (mixed u b m live n t (fun j => V j n t)) else 0)

theorem countedBound (hu : Width u) (b : Fin 11) (h : Well b.val g) (m : Mask) (k : ℕ)
    (V : ℕ → ℕ → ℕ → ℚ) (pos : ∀ j n t,0 ≤ V j n t) :
    roll g u k b m V ≤ counted u b m k (live g).card (layer b.val 2 g).card
      (layer b.val 3 g).card (old g b.val).card V := by
  unfold counted
  refine compressed hu b h m k V pos
    (fun n t => max 0 (mixed u b m (live g).card n t (fun j => V j n t)))
    (fun _ _ => le_max_left ..) ?_
  intro S sub _
  rw [sliceValue u b m S sub]
  exact le_max_right ..

#print axioms countedBound
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def Counts.size (s : Counts) := s.lit+s.one+s.two+s.three

theorem layerSeparate (g : H → Status) (b i : ℕ) :
    Disjoint (live g) (layer b i g) := by
  unfold layer
  split
  · exact separate ..
  simp

theorem layerDiff (g : H → Status) (b i j : ℕ) (ne : i ≠ j) :
    Disjoint (layer b i g) (layer b j g) := by
  unfold layer
  split_ifs <;> try simp
  refine disjoint_left.mpr fun a h k => ?_
  obtain ⟨s,l,m,e⟩ := (mem_filter.mp h).2
  obtain ⟨t,r,n,p⟩ := (mem_filter.mp k).2
  have := (Status.released.inj (e.symm.trans p)).1
  omega

theorem countTotal (g : H → Status) (b : ℕ) :
    (state b g).size + (old g b).card = Fintype.card H := by
  let S := live g ∪ layer b 1 g ∪ layer b 2 g ∪ layer b 3 g
  have two : Disjoint (live g ∪ layer b 1 g) (layer b 2 g) :=
    disjoint_union_left.mpr ⟨layerSeparate ..,layerDiff _ _ _ _ (by decide)⟩
  have three : Disjoint (live g ∪ layer b 1 g ∪ layer b 2 g) (layer b 3 g) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨layerSeparate ..,
      layerDiff _ _ _ _ (by decide)⟩,layerDiff _ _ _ _ (by decide)⟩
  have eq : (state b g).size = S.card := by
    unfold S
    rw [card_union_of_disjoint three,card_union_of_disjoint two,
      card_union_of_disjoint (layerSeparate ..)]
    rfl
  rw [eq,old,card_sdiff_of_subset (subset_univ _),card_univ]
  exact Nat.add_sub_of_le (card_le_univ S)

#print axioms countTotal
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
