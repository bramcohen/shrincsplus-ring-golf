import Uniform2754ChainWarmProofMenuZero
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu
namespace Join

/-- A suffix with no tickets leaves the first fee in force. A positive
suffix makes every further fee ordinary. -/
def Blend (suffix x first usual : Stream) :=
  ∀ n R, x n R = first n R * suffix 0 R +
    ∑ i ∈ range n,usual i R * suffix (n-i) R

variable {s x y z a b c : Stream}

theorem seed (s : Stream) : Blend s s one one := by
  intro n R
  cases n with
  | zero => simp [one]
  | succ n =>
    rw [sum_range_succ']
    simp [one]

theorem emptyBlend (s : Stream) : Blend s 0 0 0 := by intro n R;simp

theorem merge (h : Blend s x y z) (k : Blend s a b c) :
    Blend s (x+a) (y+b) (z+c) := by
  intro n R
  simp only [Pi.add_apply,h n R,k n R,add_mul,sum_add_distrib]
  ring

theorem totalBlend {I : Type} [DecidableEq I] {X Y Z : I → Stream} (u : Finset I)
    (h : ∀ i ∈ u,Blend s (X i) (Y i) (Z i)) :
    Blend s (∑ i ∈ u,X i) (∑ i ∈ u,Y i) (∑ i ∈ u,Z i) := by
  induction u using Finset.induction_on with
  | empty => simp only [sum_empty];exact emptyBlend _
  | @insert i u hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact merge (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem scaled (k : ℕ) (h : Blend s x y z) :
    Blend s (times k x) (times k y) (times k z) := by
  intro n R
  simp only [times,h n R,mul_add,mul_sum,mul_assoc]

def Compatible (f g : Pass) := ∀ s x y z,Blend s x y z → Blend s (f x) (f y) (g z)

theorem paired (L : ℕ) (v : ℕ → Ticket) (e : ∀ n, v (n+1) = v 1) :
    Compatible (transfer L v) (transfer L (fun _ => v 1)) := by
  intro s x y z h n R
  cases n with
  | zero => simp [transfer]
  | succ n =>
    rw [sum_range_succ']
    simp only [transfer,h n R,zero_mul,add_zero,Nat.succ_sub_succ_eq_sub]
    cases n with
    | zero => simp [mul_assoc]
    | succ n => simp only [e n,mul_add,mul_sum,mul_assoc]

theorem repeated {f g : Pass} (p : Compatible f g) (h : Blend s x y z) (m : ℕ) :
    Blend s (repeatPass f x m) (repeatPass f y m) (repeatPass g z m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact p _ _ _ _ ih

theorem combine (T : Recipe) {V W : ℕ → Pass} (p : ∀ i,Compatible (V i) (W i))
    (hx : Blend s x y z) (d h k : ℕ) :
    Blend s (programWord T V x d h k) (programWord T V y d h k) (programWord T W z d h k) := by
  induction d generalizing h k with
  | zero => exact hx
  | succ d ih =>
    rw [programWord,programWord,programWord]
    by_cases g : k=0
    · simp only [if_pos g];exact hx
    simp only [if_neg g]
    cases T.quote h k with
    | stop => exact hx
    | draw =>
      apply totalBlend
      intro i _
      exact scaled _ (p i _ _ _ _ (ih _ _))
    | split l =>
      by_cases e : k ≤ l*h
      · simp only [if_pos e]
        apply totalBlend
        intro m _
        apply scaled
        apply repeated (p h)
        split
        · exact hx
        exact ih _ _
      simp only [if_neg e]
      exact hx

#print axioms combine
