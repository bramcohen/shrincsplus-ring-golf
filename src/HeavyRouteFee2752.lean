import Uniform2754ChainOrderedProofNear

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace RouteDigits

open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource

set_option maxHeartbeats 1300000

def edge (h : ℕ) (r : ℤ) (i : ℕ) := R h i (tile h r i).2

def fee (h : ℕ) (F : ℕ → ℕ) : ℕ → ℤ → ℤ → ℕ
  | 0, l, r => ∑ i ∈ range h, if legal h l r i then
      (if edge h r i = size h then F i else 0) else 0
  | m+1, l, r => ∑ i ∈ range h, if legal h l r i then fee h F m r (edge h r i) else 0

def branch (h b m : ℕ) (l r : ℤ) (i : ℕ) :=
  if legal h l r i then
    (routes h b m r (edge h r i)).toFinset.image (tile h r i :: ·)
  else ∅

theorem split_fee (h b m : ℕ) (l r : ℤ) (hb : b ≤ h) (F : ℕ → ℕ) :
    ∑ g ∈ (routes h b (m+1) l r).toFinset, F (generation g) ≤
      ∑ i ∈ range h, ∑ g ∈ branch h b m l r i, F (generation g) := by
  let s := (routes h b (m+1) l r).toFinset
  let w := fun (g : List Tile) i => if g ∈ branch h b m l r i then F (generation g) else 0
  refine le_trans (b := ∑ g ∈ s, ∑ i ∈ range h, w g i) (sum_le_sum ?_) ?_
  · intro g hg
    have e := List.mem_toFinset.mp hg
    rw [routes,List.mem_flatMap] at e
    obtain ⟨i,hi,a⟩ := e
    have hi' := mem_range.mpr ((List.mem_range.mp hi).trans_le hb)
    by_cases ok : legal h l r i
    · rw [if_pos ok] at a
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp a
      have u : tile h r i :: tail ∈ branch h b m l r i := by
        rw [branch,if_pos ok]
        exact mem_image_of_mem _ (List.mem_toFinset.mpr ht)
      refine le_trans ?_ (single_le_sum (f := w (tile h r i :: tail)) (fun _ _ => Nat.zero_le _) hi')
      simp [w,u]
    · simp [ok] at a
  · rw [sum_comm]
    apply sum_le_sum
    intro i _
    simp only [w,← sum_filter]
    exact sum_le_sum_of_subset (fun _ hg => (mem_filter.mp hg).2)

theorem routes_le (h b : ℕ) (hb : b ≤ h) (F : ℕ → ℕ) (m : ℕ) (l r : ℤ) :
    ∑ g ∈ (routes h b (m+1) l r).toFinset, F (generation g) ≤ fee h F m l r := by
  induction m generalizing l r with
  | zero =>
    refine (split_fee h b 0 l r hb F).trans ?_
    rw [fee]
    apply sum_le_sum
    intro i _
    by_cases a : legal h l r i
    · by_cases e : edge h r i = size h <;>
        simp [branch,a,routes,e,generation,tile]
    · simp [branch,a]
  | succ m ih =>
    refine (split_fee h b (m+1) l r hb F).trans ?_
    rw [fee]
    apply sum_le_sum
    intro i _
    by_cases a : legal h l r i
    · rw [branch,if_pos a,if_pos a,sum_image (by
        intro g _ t _ e
        exact (List.cons.inj e).2)]
      refine le_trans ?_ (ih r (edge h r i))
      apply sum_le_sum
      intro g hg
      have len := (lastRoute hb (Nat.succ_pos m) (List.mem_toFinset.mp hg)).1
      cases g with
      | nil => simp at len
      | cons x xs => exact le_rfl
    · simp [branch,a]

theorem templates_le (h m : ℕ) (F : ℕ → ℕ) :
    ∑ g ∈ templates h (m+1), F (generation g) ≤ fee h F m (-1) 0 :=
  routes_le h _ (min_le_left ..) F m (-1) 0

theorem card_le (h m : ℕ) :
    (templates h (m+1)).card ≤ fee h (fun _ => 1) m (-1) 0 := by
  simpa using templates_le h m (fun _ => 1)

end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
