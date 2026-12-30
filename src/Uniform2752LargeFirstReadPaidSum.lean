import Uniform2752LargeFirstReadPaidRows
import Uniform2752LargeFirstReadRootWindow
import Uniform2752LargeFirstReadAccountRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board

variable {H N : Type} {h : ℕ} {t : Timeline} {c : Change} {B : Finset (ℕ × ℕ)}
    [Fintype H] [Fintype N] [DecidableEq H] [DecidableEq N]
local notation "X" => Board t c H (Keys B) N h

def paying (j n f : ℕ) (g : Bool) (v : Interval) :=
  (range 36).filter fun s => s ≠ j ∧ included j n f s ∧ reaches s g v

def offer (D : ℕ → Finset (ℕ × ℕ)) (a : ℕ → ℕ × ℕ → ℚ)
    (v : Interval) (s : ℕ) := 2048 * ∑ i ∈ D s, increment (a s) i v

theorem offer_nn (D : ℕ → Finset (ℕ × ℕ)) (a : ℕ → ℕ × ℕ → ℚ)
    (ha : ∀ s i, 0 ≤ a s i) (v : Interval) (s : ℕ) : 0 ≤ offer D a v s :=
  mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (ha _ i) (Donor.Leg.nonneg _))

theorem paid_sum (w : Path) (j n f : ℕ) (g : Bool) (M : Fin 11 → Miss)
    (D : ℕ → Finset (ℕ × ℕ)) (a : ℕ → ℕ × ℕ → ℚ)
    (ha : ∀ s i, 0 ≤ a s i) (supp : ∀ s i, a s i ≠ 0 → i ∈ D s)
    (src : ∀ s i, a s i ≠ 0 → rooted w s i)
    (loc : X → Interval) (atPaid : ∀ i : Keys B, loc (paid i) = atPoint i.val.1 i.val.2)
    (z : X) (fresh : (loc z).continued = false) (dest : Reads.target w (loc z) g)
    (stop : (loc z).start ≤ 45) (guard : g = true → (loc z).start = 44)
    (rows : ∀ s ∈ paidDates j M c, s ≤ 35 → included j n f s) :
    ordinaryExtra loc a (paidDates j M c) z ≤
      (∑ s ∈ paying j n f g (loc z), offer D a (loc z) s) / Retained.Prefix.scale (loc z) := by
  let U := paidDates j M c
  have nn := offer_nn D a ha (loc z)
  have total : (∑ s ∈ U, offer D a (loc z) s) ≤
      ∑ s ∈ paying j n f g (loc z), offer D a (loc z) s := by
    let S := U.filter fun s => reaches s g (loc z)
    have sub : S ⊆ paying j n f g (loc z) := by
      intro s hs
      obtain ⟨mem,window⟩ := mem_filter.mp hs
      have hi := early_of_reaches window stop guard
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        (mem_filter.mp (mem_filter.mp mem).1).2.1,rows s mem hi,window⟩
    refine le_trans (le_of_eq (Eq.symm (sum_subset (filter_subset _ U) ?_)))
      (sum_le_sum_of_subset_of_nonneg sub (fun s _ _ => nn s))
    intro s hs no
    have out : ¬ reaches s g (loc z) := fun h => no (mem_filter.mpr ⟨hs,h⟩)
    rw [offer,sum_eq_zero (fun i _ => window_zero (a s) (src s) dest out i),mul_zero]
  refine le_trans ?_ (div_le_div_of_nonneg_right total (by unfold Retained.Prefix.scale; positivity))
  rw [sum_div]
  conv_rhs => rw [← sum_attach]
  refine sum_le_sum fun s _ => ?_
  refine (incoming_bound (a s.val) (ha _) (D s.val) (supp _) loc atPaid z fresh).trans ?_
  rw [offer,Retained.Prefix.scale,mul_div_mul_left _ _ (by norm_num : (2048:ℚ) ≠ 0)]

#print axioms paid_sum
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
