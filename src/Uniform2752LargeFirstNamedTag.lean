import Uniform2752LargeFirstNamedFee

/-! Gather all large lists and all guard injections for one fixed near
label. The last step splits its mass according to the observed bit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {q h : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (a : Fin 6) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (M : Fin 11 → Miss)

def namedTag (l : Fin q) :=
  (∑ g : Fin h → Fin q, if positioned (relSites k (r,v)) 0 g δ then
    ∑ xs ∈ D with nearTag xs = a.val+1, namedFee P k j xs t r M S K T v a l else 0) /
      (Fintype.card (Fin q → Tape45 (Event.width k)) : ℚ)

theorem namedTag_total (en : ∀ xs ∈ D, Enumerated xs) :
    (∑ l, namedTag P k j t S K T δ D a r v M l) =
      tagWeight P k j t S K T δ D (a.val+1) r v M := by
  unfold namedTag tagWeight
  rw [← sum_div,sum_comm]
  apply congrArg (· / _)
  refine sum_congr rfl fun g _ => ?_
  split
  · rw [sum_comm]
    refine sum_congr rfl fun xs hx => ?_
    exact namedFee_total P k j xs t r M S K T v a
      (en xs (mem_filter.mp hx).1) (mem_filter.mp hx).2
  exact sum_const_zero

def exitWeight (e : Bool) (l : Fin q) :=
  namedTag P k j t S K T δ D a r v M l *
    BoundaryFrame.exitShare (Event.path k r) j a (bundle45 k v) l e

theorem exit_total (en : ∀ xs ∈ D, Enumerated xs) :
    (∑ e, ∑ l, exitWeight P k j t S K T δ D a r v M e l) =
      tagWeight P k j t S K T δ D (a.val+1) r v M := by
  unfold exitWeight
  rw [sum_comm]
  simp only [← mul_sum,BoundaryFrame.share_sum,mul_one]
  exact namedTag_total P k j t S K T δ D a r v M en

theorem exit_nonneg (e : Bool) (l : Fin q) :
    0 ≤ exitWeight P k j t S K T δ D a r v M e l := by
  unfold exitWeight namedTag
  refine mul_nonneg (div_nonneg (sum_nonneg fun g _ => ?_) (by positivity))
    (BoundaryFrame.share_nonneg ..)
  split
  · exact sum_nonneg fun _ _ => namedFee_nonneg ..
  exact le_rfl

theorem exit_live (e : Bool) (l : Fin q)
    (live : exitWeight P k j t S K T δ D a r v M e l ≠ 0) :
    tapeCounts (bundle45 k v) (Event.path k r) t ∧
    (BoundaryFrame.frame (Event.path k r) j).atSite a.val
      ((bundle45 k v).pos l (j+1+a.val)) (1024+((2^a.val : ℕ) : ℤ)) ∧
    BoundaryFrame.exitShare (Event.path k r) j a (bundle45 k v) l e ≠ 0 := by
  unfold exitWeight at live
  suffices h : ∃ xs, namedFee P k j xs t r M S K T v a l ≠ 0 by
    obtain ⟨xs,hs⟩ := h
    obtain ⟨count,mark⟩ := namedFee_live P k j xs t r M S K T v a l hs
    exact ⟨count,mark,right_ne_zero_of_mul live⟩
  by_contra! all
  apply left_ne_zero_of_mul live
  simp [namedTag,all]

theorem zero_nonneg :
    0 ≤ tagWeight P k j t S K T δ D 0 r v M := by
  unfold tagWeight
  refine div_nonneg (sum_nonneg fun g _ => ?_) (by positivity)
  split
  · exact sum_nonneg fun _ _ => raw_nonneg ..
  exact le_rfl

theorem zero_counts (live : tagWeight P k j t S K T δ D 0 r v M ≠ 0) :
    tapeCounts (bundle45 k v) (Event.path k r) t := by
  by_contra bad
  have zero (xs : List Arc) : rawMass P k j xs t r M S K T v = 0 := by
    by_contra nz
    exact bad (raw_counts P k j xs t r M S K T v nz)
  exact live (by simp [tagWeight,zero])

#print axioms namedTag_total
#print axioms exit_total
#print axioms exit_nonneg
#print axioms exit_live
#print axioms zero_nonneg
#print axioms zero_counts
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
