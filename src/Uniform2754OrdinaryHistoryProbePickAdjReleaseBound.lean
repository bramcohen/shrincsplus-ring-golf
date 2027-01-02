import Uniform2754OrdinaryHistoryProbePickAdjExtension
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
section
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}

def regularSend (g : H → Status) :=
  ∀ j a i r,g j = .released a i r true → r=1 ∨ r=2

def recentMarks (S : Finset H) (g : H → Status) (b : ℕ) :=
  S.filter (tagged g (b-2) 2) ∪ S.filter (tagged g (b-3) 2)

theorem recentSize (S : Finset H) (h : Paired.History2754Arrival.unique g) (b : ℕ) :
    (recentMarks S g b).card ≤ min 2 S.card := by
  have one (a : ℕ) : (S.filter (tagged g a 2)).card ≤ 1 :=
    card_le_one.mpr fun _ hx _ hy => h a 2 (Or.inl rfl) _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  exact le_min ((card_union_le _ _).trans (Nat.add_le_add (one _) (one _)))
    (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))

theorem newRate (hu : Width u) (h : regularSend g) (S : Finset H)
    {j : H} (hj : j ∈ S) (off : (g j).live=false) (i : ℕ) :
    4096 * (g j).rate u b i ≤ if j ∈ recentMarks S g b then 4 else 2 := by
  cases e : g j with
  | centered => simp [e,Status.live] at off
  | pending =>
    rw [Status.rate]
    split <;> linarith [startSmall hu b]
  | released a k r m =>
    have tag : premium r m=1 ∨ (premium r m=2 ∧
        (b-a=2 ∨ b-a=3 → j ∈ recentMarks S g b)) := by
      cases m
      · exact Or.inl rfl
      rcases h j a k r e with rfl|rfl
      · exact Or.inl rfl
      refine Or.inr ⟨rfl,?_⟩
      intro age
      rcases age with age|age
      · exact mem_union_left _ (mem_filter.mpr ⟨hj,k,by rw [show b-2=a by omega];exact e⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hj,k,by rw [show b-3=a by omega];exact e⟩)
    rw [Status.rate]
    rcases tag with t|⟨t,p⟩ <;> rw [t] <;> unfold enter <;>
      split_ifs <;> norm_num <;> exact (by apply ‹j ∉ recentMarks S g b›;apply p;omega)
end

variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


theorem recentUpper (hu : Width u) (h : regularSend g) (un : Paired.History2754Arrival.unique g)
    (S : Finset H) (off : ∀ j ∈ S,(g j).live=false) (indices : H → ℕ)
    (f : ℕ → ℚ) (pos : ∀ i,0 ≤ f i) :
    (∑ x ∈ S.powerset,(∏ j ∈ x,4096 * (g j).rate u b (indices j))*f x.card) ≤
      dualTag S.card (min 2 S.card) f := by
  have sub : recentMarks S g b ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  refine dualExtension sub (recentSize S un b) (min_le_right _ _)
    (fun j _ => mul_nonneg (by norm_num) (Status.ratePos ..)) ?_ ?_ f pos
  · intro j hj nt
    exact (newRate (b:=b) hu h S hj (off j hj) (indices j)).trans_eq (if_neg nt)
  intro j hj
  exact (newRate (b:=b) hu h S (sub hj) (off j (sub hj)) (indices j)).trans_eq (if_pos hj)
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
