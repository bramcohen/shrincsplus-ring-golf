import Uniform2752LargeFirstRouteFactor
import Uniform2752LargeFirstExitShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh
open Finset SweepMatrix Contacts Paths Batch Donor Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
variable {q : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k))

theorem raw_nonneg : 0 ≤ rawMass P k j xs t r M S K T v := by
  rw [raw_factor]
  refine mul_nonneg (footprintFee_nonneg ..) ?_
  unfold Contacts.Sieve.Small.routePrice
  apply choices_nonneg
  intro ys
  unfold Contacts.Sieve.Small.markerPrice Contacts.Sieve.Small.assignments
  split
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  exact le_rfl

theorem raw_counts (h : rawMass P k j xs t r M S K T v ≠ 0) :
    tapeCounts (bundle45 k v) (Event.path k r) t := by
  rw [raw_factor] at h
  exact footprintFee_counts k j xs t r M S K T v (left_ne_zero_of_mul h)

def namedFee (a : Fin 6) (l : Fin q) : ℚ :=
  if h : Enumerated xs ∧ nearTag xs = a.val+1 then
    footprintFee k j xs t r M S K T v *
      namedRoute (BoundaryFrame.frame (Event.path k r) j) (bundle45 k v) (j+1) xs
        (P.len xs) (P.need xs) (tag_index h.1 a h.2).choose l
  else 0

variable (a : Fin 6)

theorem namedFee_total (e : Enumerated xs) (ha : nearTag xs = a.val+1) :
    (∑ l, namedFee P k j xs t r M S K T v a l) = rawMass P k j xs t r M S K T v := by
  simp only [namedFee,dif_pos (And.intro e ha),← mul_sum,route_total]
  rw [raw_factor,BoundaryFrame.original]

theorem namedFee_nonneg (l : Fin q) : 0 ≤ namedFee P k j xs t r M S K T v a l := by
  unfold namedFee
  split
  · exact mul_nonneg (footprintFee_nonneg ..) (named_nonneg ..)
  exact le_rfl

theorem namedFee_live (l : Fin q) (live : namedFee P k j xs t r M S K T v a l ≠ 0) :
    tapeCounts (bundle45 k v) (Event.path k r) t ∧
    (BoundaryFrame.frame (Event.path k r) j).atSite a.val
      ((bundle45 k v).pos l (j+1+a.val)) (1024+((2^a.val : ℕ) : ℤ)) := by
  unfold namedFee at live
  split at live
  next h =>
    refine ⟨footprintFee_counts k j xs t r M S K T v (left_ne_zero_of_mul live),?_⟩
    have mark := named_marker _ _ _ _ _ _ _ _ (right_ne_zero_of_mul live)
    obtain ⟨age,tip⟩ := (tag_index h.1 a h.2).choose_spec
    rw [age,tip] at mark
    exact mark.2.2
  exact (live rfl).elim

#print axioms raw_nonneg
#print axioms raw_counts
#print axioms namedFee_total
#print axioms namedFee_nonneg
#print axioms namedFee_live
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh
