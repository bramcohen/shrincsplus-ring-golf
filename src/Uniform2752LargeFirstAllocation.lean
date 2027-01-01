import Uniform2752LargeFirstExpanded

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh

variable {q : ℕ}

/-- A label may be reused at different dates. Its position is unique
at any one date. -/
def consistent (A : Finset (ℕ × ℕ)) (f : A → Fin q) :=
  ∀ u v : A, u.val.1 = v.val.1 → f u = f v → u = v

def realizes (p : Tapes (Fin q)) (A : Finset (ℕ × ℕ)) (f : A → Fin q) :=
  ∀ u : A, (p.pos (f u) u.val.1).val = u.val.2

theorem realizes_consistent {p : Tapes (Fin q)} {A : Finset (ℕ × ℕ)} {f : A → Fin q}
    (h : realizes p A f) : consistent A f := by
  intro u v date label
  apply Subtype.ext
  exact Prod.ext date (by rw [← h u,← h v,date,label])

theorem labels_iff (p : Tapes (Fin q)) (A : Finset (ℕ × ℕ)) :
    (∀ u ∈ A, occupied p u.1 u.2) ↔ ∃ f : A → Fin q, consistent A f ∧ realizes p A f := by
  constructor
  · intro h
    have hit (u : A) := h u.val u.property
    let f : A → Fin q := fun u => Classical.choose (hit u)
    have ok : realizes p A f := fun u => Classical.choose_spec (hit u)
    exact ⟨f,realizes_consistent ok,ok⟩
  · rintro ⟨f,_,ok⟩ u hu
    exact ⟨f ⟨u,hu⟩,ok ⟨u,hu⟩⟩

def legalLabels (q : ℕ) (A : Finset (ℕ × ℕ)) :=
  (univ : Finset (A → Fin q)).filter (consistent A)

theorem label_sum (p : Tapes (Fin q)) (A : Finset (ℕ × ℕ)) (a : ℚ) (ha : 0 ≤ a) :
    (if ∀ u ∈ A, occupied p u.1 u.2 then a else 0) ≤
      ∑ f ∈ legalLabels q A, if realizes p A f then a else 0 := by
  have nn (f : A → Fin q) : 0 ≤ if realizes p A f then a else 0 := by split <;> simp [ha]
  split
  · next h =>
      obtain ⟨f,good,ok⟩ := (labels_iff p A).mp h
      have hmem : f ∈ legalLabels q A := mem_filter.mpr ⟨mem_univ _,good⟩
      exact (if_pos ok : (if realizes p A f then a else 0) = a).ge.trans
        (single_le_sum (fun x _ => nn x) hmem)
  exact sum_nonneg fun x _ => nn x

end Refresh

namespace Refresh
open Contacts Paths Batch
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def labeled (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (M : Fin 11 → Miss) (K : Consts) (T : ℕ → Terms) : ℚ :=
  if summaryTests k j t a r M then
    let S := ordinaryDates j M
    let w := Event.path k r
    ∑ m ∈ plans w S j T, ∑ f ∈ legalLabels q (footprint w S m),
      if realizes (Event.tapes k a) (footprint w S m) f then
        pickCost S K T m * selected P k j b a r else 0
  else 0

theorem expanded_le_labeled (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (M : Fin 11 → Miss) (K : Consts) (T : ℕ → Terms) :
    expanded P k j b t a r M K T ≤ labeled P k j b t a r M K T := by
  unfold expanded labeled
  split
  · dsimp only
    rw [sum_filter]
    refine sum_le_sum fun m _ => ?_
    apply label_sum
    exact mul_nonneg (prod_nonneg fun _ _ => pricePick_nonneg K _ _) (selected0 P k j b a r)
  exact le_rfl

end Refresh

#print axioms Refresh.realizes_consistent
#print axioms Refresh.label_sum
#print axioms Refresh.expanded_le_labeled
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
