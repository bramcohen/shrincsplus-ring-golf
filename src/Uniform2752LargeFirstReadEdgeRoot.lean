import Uniform2752LargeFirstReadEdgeRate
import Uniform2752InteriorBandSmallColumn
import Uniform2752RetainedPrefixCredit
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large

theorem before_nine (w : Path) (j : ℕ) (v : Interval) (dest : distant w v.start v.src)
    (lt : v.start-j < 9) (x : Arc) (hx : x ∈ arcs) : arcEdge w j v x = 0 := by
  by_contra nz
  exact lt.not_ge (first_guard w j v _ _ (mem_filter.mp hx).2 dest nz)

theorem rate_direct (w : Path) (j : ℕ) (v : Interval) (g : Bool)
    (dest : Reads.target w v g) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs) :
    ∑ x ∈ retained S, arcEdge w j v x / Direct.surcharge x ≤
      directRate false g (v.start-j) / 2048 := by
  unfold directRate
  split
  · rename_i short
    have far : distant w v.start v.src := by simpa [Reads.target,short.1] using dest
    split
    · exact ten_direct w j v (by assumption) S m ok
    split
    · exact nine_direct w j v far (by assumption) S m ok
    have lt : v.start-j < 9 := by have := short.2; omega
    rw [sum_eq_zero (fun x hx => by
      rw [before_nine w j v far lt x (ok (mem_filter.mp hx).1),zero_div]),zero_div]
  rename_i other
  exact regular_direct w j v (short_regular w j v g dest other) S m ok

theorem rate_triple (w : Path) (j : ℕ) (v : Interval) (g : Bool)
    (dest : Reads.target w v g) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs)
    (early : S ⊆ Direct.early) :
    ∑ x ∈ S, arcEdge w j v x ≤ directRate true g (v.start-j) / 2048 := by
  unfold directRate
  split
  · rename_i short
    have far : distant w v.start v.src := by simpa [Reads.target,short.1] using dest
    split
    · exact ten_triple w j v (by assumption) S m early
    split
    · exact nine_three w j v far (by assumption) S m ok early
    have lt : v.start-j < 9 := by have := short.2; omega
    rw [sum_eq_zero (fun x hx => before_nine w j v far lt x (ok hx)),zero_div]
  rename_i other
  exact regular_triple w j v (short_regular w j v g dest other) S m ok early

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

theorem rate_column {m : ℕ} (w : Path) (j : ℕ) (v : Interval) (g : Bool)
    (dest : Reads.target w v g) (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 8) (a : Fin m → ℚ)
    (edge : ∀ x, a x ≠ 0 → 0 < x.val ∧ x.val < 2^i ∧ a x = firstEdge w j v i x.val) :
    ∑ x, a x ≤ (2^(i+1)-1) * (interiorRate g (v.start-j) / 2048) := by
  by_cases early : v.start-j < 10
  · have zero (x : Fin m) : a x = 0 := by
      by_contra nz
      obtain ⟨pos,lt,eq⟩ := edge x nz
      rw [eq] at nz
      cases g
      · exact early.not_ge (first_normal w j v i x.val lt.le dest nz)
      have nine : v.start-j = 9 := by
        have := first_guard w j v i x.val lt.le dest nz
        omega
      exact pos.ne' (nine_far w j v dest nine i x.val lt.le nz)
    simp only [zero,sum_const_zero]
    exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
      (div_nonneg (interiorRate_nn _ _) (by norm_num))
  by_cases short : g = true ∧ v.start-j ≤ 10
  · have ten : v.start-j = 10 := le_antisymm short.2 (by omega)
    rw [interiorRate,if_pos short.2,if_pos ⟨short.1,ten⟩]
    exact ten_column w j v ten i lo hi a edge
  have eq : interiorRate g (v.start-j) = Sieve.Columns.rho (v.start-j) := by
    unfold interiorRate
    split
    · have ten : v.start-j = 10 := by omega
      rw [if_neg (fun h => short ⟨h.1,ten.le⟩),Sieve.Columns.rho,if_pos ten]
    rfl
  rw [eq,← mul_one_div (Sieve.Columns.rho _)]
  exact regular_column w j v (short_regular w j v g dest short) i hi a edge

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Columns Sieve.Large

theorem rate_large (w : Path) (j : ℕ) (v : Interval) (b : Bool) (dest : Reads.target w v b) (g : Fin 3) :
    ∑ x, largeArray w j v g x ≤ units g * (interiorRate b (v.start-j) / 2048) := by
  rw [Sieve.Large.units,show 4+g.val = 3+g.val+1 by omega]
  refine rate_column w j v b dest (3+g.val) (by omega) (by omega) _ ?_
  intro x nz
  unfold largeArray at nz ⊢
  split
  · rename_i h
    exact ⟨h.2.1,h.2.2,rfl⟩
  rename_i h
  exact (nz (if_neg h)).elim

theorem rate_small (w : Path) (j : ℕ) (v : Interval) (b : Bool) (dest : Reads.target w v b) (g : Fin 3) :
    ∑ x, smallArray w j v (g,x) ≤ Sieve.Small.factor g * (interiorRate b (v.start-j) / 2048) := by
  rw [Sieve.Small.factor,show 7+g.val = 6+g.val+1 by omega]
  refine rate_column w j v b dest (6+g.val) (by omega) (by omega) _ ?_
  intro x nz
  unfold smallArray at nz ⊢
  split
  · rename_i h
    exact ⟨h.1,h.2,rfl⟩
  rename_i h
  exact (nz (if_neg h)).elim

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

def shortHead (v : Interval) : Interval := {v with finish := v.start}

def headRate (v : Interval) (a : ℚ) :=
  if v.continued then 0 else a / Retained.Prefix.scale v

theorem headRate_nn (v : Interval) {a : ℚ} (ha : 0 ≤ a) : 0 ≤ headRate v a := by
  unfold headRate
  split
  · exact le_rfl
  exact div_nonneg ha (Retained.Prefix.scale_pos v).le

theorem first_scale (w : Path) (j : ℕ) (v : Interval) (i x : ℕ) :
    firstEdge w j v i x = (if v.continued then 0 else
      firstEdge w j (shortHead v) i x / 2^(v.finish-v.start)) := by
  simp only [firstEdge,pointEdge,shortHead,Nat.sub_self,pow_zero,div_one,leg]
  split <;> rfl

theorem scale_sum {I : Type} (v : Interval) (S : Finset I) (p f : I → ℚ) (a b : ℚ)
    (eq : ∀ i, p i = if v.continued then 0 else f i / 2^(v.finish-v.start))
    (cap : ∑ i ∈ S, f i ≤ a * (b / 2048)) :
    ∑ i ∈ S, p i ≤ a * headRate v b := by
  simp only [eq,headRate]
  split
  · simp
  rw [← sum_div,Retained.Prefix.scale,show a * (b / (2048 * 2^(v.finish-v.start))) =
    a * (b / 2048) / 2^(v.finish-v.start) by ring]
  exact div_le_div_of_nonneg_right cap (by positivity)

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large

theorem scaled_direct (w : Path) (j : ℕ) (v : Interval) (g : Bool)
    (dest : v.continued = false → Reads.target w v g) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs) :
    ∑ x ∈ retained S, arcEdge w j v x / Direct.surcharge x ≤
      headRate v (directRate false g (v.start-j)) := by
  by_cases fresh : v.continued = false
  swap
  · have yes : v.continued = true := by cases h : v.continued <;> simp_all
    simp [largeArray,smallArray,arcEdge,firstEdge,pointEdge,yes,headRate]
  have good := dest fresh
  have cap := rate_direct w j (shortHead v) g good S m ok
  rw [← one_mul (headRate _ _)]
  refine scale_sum v (retained S) _ (fun x => arcEdge w j (shortHead v) x / Direct.surcharge x)
    1 _ ?_ (by rw [one_mul]; exact cap)
  intro x
  unfold arcEdge
  rw [first_scale w j v]
  split
  · exact zero_div _
  exact div_right_comm _ _ _

theorem scaled_triple (w : Path) (j : ℕ) (v : Interval) (g : Bool)
    (dest : v.continued = false → Reads.target w v g) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs)
    (early : S ⊆ Direct.early) :
    ∑ x ∈ S, arcEdge w j v x ≤ headRate v (directRate true g (v.start-j)) := by
  by_cases fresh : v.continued = false
  swap
  · have yes : v.continued = true := by cases h : v.continued <;> simp_all
    simp [largeArray,smallArray,arcEdge,firstEdge,pointEdge,yes,headRate]
  have good := dest fresh
  rw [← one_mul (headRate _ _)]
  refine scale_sum v S _ (arcEdge w j (shortHead v)) 1 _
    (fun x => first_scale w j v x.1.val x.2.val) ?_
  rw [one_mul]
  exact rate_triple w j (shortHead v) g good S m ok early

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large

theorem scaled_large (w : Path) (j : ℕ) (v : Interval) (b : Bool)
    (dest : v.continued = false → Reads.target w v b) (g : Fin 3) :
    ∑ x, largeArray w j v g x ≤ Sieve.Large.units g *
      headRate v (interiorRate b (v.start-j)) := by
  by_cases fresh : v.continued = false
  swap
  · have yes : v.continued = true := by cases h : v.continued <;> simp_all
    simp [largeArray,smallArray,arcEdge,firstEdge,pointEdge,yes,headRate]
  have good := dest fresh
  refine scale_sum v univ _ (largeArray w j (shortHead v) g) _ _ ?_
    (rate_large w j (shortHead v) b good g)
  intro x
  unfold largeArray
  split
  · exact first_scale w j v _ _
  split <;> simp

theorem scaled_small (w : Path) (j : ℕ) (v : Interval) (b : Bool)
    (dest : v.continued = false → Reads.target w v b) (g : Fin 3) :
    ∑ x, smallArray w j v (g,x) ≤ Sieve.Small.factor g *
      headRate v (interiorRate b (v.start-j)) := by
  by_cases fresh : v.continued = false
  swap
  · have yes : v.continued = true := by cases h : v.continued <;> simp_all
    simp [largeArray,smallArray,arcEdge,firstEdge,pointEdge,yes,headRate]
  have good := dest fresh
  refine scale_sum v univ _ (fun x => smallArray w j (shortHead v) (g,x)) _ _ ?_
    (rate_small w j (shortHead v) b good g)
  intro x
  unfold smallArray
  split
  · exact first_scale w j v _ _
  split <;> simp

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

def rootRate (b : Bool) (j : ℕ) (g : Bool) (s : ℕ) :=
  if b then directRate true g (s-j)
  else 26 * interiorRate g (s-j) + directRate false g (s-j)

theorem rootRate_nn (b : Bool) (j : ℕ) (g : Bool) (s : ℕ) : 0 ≤ rootRate b j g s := by
  unfold rootRate
  split
  · exact directRate_nn _ _ _
  exact add_nonneg (mul_nonneg (by norm_num) (interiorRate_nn _ _)) (directRate_nn _ _ _)

theorem ordinary_rate (j : ℕ) (g : Bool) (v : Interval) :
    headRate v (rootRate false j g v.start) =
      26 * headRate v (interiorRate g (v.start-j)) +
        headRate v (directRate false g (v.start-j)) := by
  unfold headRate rootRate
  split
  · ring
  simp only [Bool.false_eq_true,if_false,add_div,mul_div_assoc]

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
