import Uniform2754ChainRimCook

/-! A memo-table certificate for `cook`. A table `T h k` of tickets dominates every `cook` node
on a domain closed under the children of the recursion, given one local check per node:
the cook step evaluated on the table's children is at most the table entry, on a box of
coordinates `n ≤ N, s ≤ S, j ≤ J`. The node operators only need to be monotone on that box;
`push`, `chargeN`, finite sums and `many` are. The table may round its entries up. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
set_option autoImplicit false

namespace CookCert

/-- `X ≤ Y` on the box `n ≤ N, s ≤ S, j ≤ J`. -/
def LeOn (N S J : ℕ) (X Y : Tickets) : Prop := ∀ n ≤ N, ∀ s ≤ S, ∀ j ≤ J, X n s j ≤ Y n s j

/-- Monotone on the box. -/
def MonoOn (N S J : ℕ) (V : NOp) : Prop := ∀ X Y, LeOn N S J X Y → LeOn N S J (V X) (V Y)

variable {N S J : ℕ}

theorem LeOn.refl (X : Tickets) : LeOn N S J X X := fun _ _ _ _ _ _ => le_rfl

theorem LeOn.trans {X Y Z : Tickets} (a : LeOn N S J X Y) (b : LeOn N S J Y Z) : LeOn N S J X Z :=
  fun n hn s hs j hj => (a n hn s hs j hj).trans (b n hn s hs j hj)

theorem push_mono (v : ℕ → Ticket) : MonoOn N S J (push v) := by
  intro X Y h n hn s hs j hj
  cases n with
  | zero => exact le_rfl
  | succ n =>
    have h0 := h n (by omega) s hs j hj
    have h1 := h n (by omega) s hs (j-1) (by omega)
    have h2 := h n (by omega) (s-1) (by omega) j hj
    have h3 := h n (by omega) (s-1) (by omega) (j-1) (by omega)
    by_cases hj0 : j = 0 <;> by_cases hs0 : s = 0 <;>
      simp only [push, hj0, hs0, if_true, if_false, add_zero] at h0 h1 h2 h3 ⊢ <;> gcongr

theorem zero_mono : MonoOn N S J (fun _ => 0) := fun _ _ _ => LeOn.refl _

theorem chargeN_le (b : ℕ) {X Y : Tickets} (h : LeOn N S J X Y) :
    LeOn N S J (chargeN b X) (chargeN b Y) :=
  fun n hn s hs j hj => Nat.mul_le_mul_left _ (h n hn s hs j hj)

theorem sum_le {ι : Type} (I : Finset ι) {X Y : ι → Tickets} (h : ∀ i ∈ I, LeOn N S J (X i) (Y i)) :
    LeOn N S J (∑ i ∈ I, X i) (∑ i ∈ I, Y i) := by
  intro n hn s hs j hj
  simp only [Finset.sum_apply]
  exact Finset.sum_le_sum fun i hi => h i hi n hn s hs j hj

theorem many_le {V : NOp} (hV : MonoOn N S J V) {X Y : Tickets} (h : LeOn N S J X Y) (m : ℕ) :
    LeOn N S J (many V X m) (many V Y m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact hV _ _ ih

/-- The cook step with the children read from a table. -/
def step (R : Recipe) (V : ℕ → NOp) (x : Tickets) (T : ℕ → ℕ → Tickets) (h k : ℕ) : Tickets :=
  match R.quote h k with
  | .stop => x
  | .draw => ∑ v ∈ R.bands h, chargeN (roundUp 1 (min v k) k) (V v (T h (k-v)))
  | .split c =>
    if k ≤ c*h then
      ∑ m ∈ range (c+1), chargeN (roundUp m 1 m.factorial)
        (many (V h) (if k ≤ m*h then x else T (R.down h) (k-m*h)) m)
    else x

/-- The certificate: base, local checks, and closure of the domain under the children. -/
structure Cert (R : Recipe) (V : ℕ → NOp) (x : Tickets) (T : ℕ → ℕ → Tickets)
    (Dom : ℕ → ℕ → Prop) (N S J : ℕ) : Prop where
  mono : ∀ v, MonoOn N S J (V v)
  base : ∀ h k, Dom h k → LeOn N S J x (T h k)
  check : ∀ h k, Dom h k → k ≠ 0 → LeOn N S J (step R V x T h k) (T h k)
  draw : ∀ h k, Dom h k → k ≠ 0 → R.quote h k = .draw → ∀ v ∈ R.bands h, Dom h (k-v)
  split : ∀ h k c, Dom h k → k ≠ 0 → R.quote h k = .split c → k ≤ c*h →
    ∀ m ≤ c, ¬ k ≤ m*h → Dom (R.down h) (k-m*h)

theorem cook_le {R : Recipe} {V : ℕ → NOp} {x : Tickets} {T : ℕ → ℕ → Tickets}
    {Dom : ℕ → ℕ → Prop} (C : Cert R V x T Dom N S J) :
    ∀ n h k, Dom h k → LeOn N S J (cook R V x n h k) (T h k) := by
  intro n
  induction n with
  | zero => intro h k hd; exact C.base h k hd
  | succ n ih =>
    intro h k hd
    rw [cook]
    by_cases z : k = 0
    · simp only [if_pos z]; exact C.base h k hd
    simp only [if_neg z]
    refine LeOn.trans ?_ (C.check h k hd z)
    unfold step
    rcases hq : R.quote h k with _ | _ | c
    · exact LeOn.refl _
    · exact sum_le _ fun v hv => chargeN_le _ (C.mono v _ _ (ih h (k-v) (C.draw h k hd z hq v hv)))
    · by_cases e : k ≤ c*h
      · simp only [if_pos e]
        refine sum_le _ fun m hm => chargeN_le _ (many_le (C.mono h) ?_ m)
        have hm' := Nat.lt_succ_iff.mp (mem_range.mp hm)
        by_cases a : k ≤ m*h
        · simp only [if_pos a]; exact LeOn.refl _
        · simp only [if_neg a]
          exact ih _ _ (C.split h k c hd z hq e m hm' a)
      · simp only [if_neg e]; exact LeOn.refl _

#print axioms cook_le

end CookCert
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP
