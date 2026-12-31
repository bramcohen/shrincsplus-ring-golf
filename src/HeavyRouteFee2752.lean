import HeavyRouteCover2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RouteDigits

open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource

theorem routes_le (h b : ℕ) (hb : b ≤ h) (F : ℕ → ℕ) (m : ℕ) (l r : ℤ) :
    ∑ g ∈ (routes h b (m+1) l r).toFinset, F (generation g) ≤ fee h F m l r := by
  induction m generalizing l r with
  | zero =>
    refine (split_fee h b 0 l r hb F).trans ?_
    rw [fee]
    apply sum_le_sum
    intro i _
    by_cases a : Cover.legal h l r i
    · by_cases e : edge h r i = size h <;>
        simp [branch,a,routes,e,generation,tile]
    · simp [branch,a]
  | succ m ih =>
    refine (split_fee h b (m+1) l r hb F).trans ?_
    rw [fee]
    apply sum_le_sum
    intro i _
    by_cases a : Cover.legal h l r i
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

#print axioms routes_le
#print axioms templates_le
#print axioms card_le
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
