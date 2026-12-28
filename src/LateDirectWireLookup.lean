import LateDirectWire

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Wire
open _root_.Uniform2754.LateProduct.Fast
set_option maxHeartbeats 250000

structure Checks (D : Bank.Run.Frame) (K : Bank.Run.Directory) (P : Bank.Run.Prices)
    (u b n C : Nat) (I X : Bank.Run.Values) : Prop where
  groups : ∀ g < 29, Bank.Run.group D K P u b n C I X g = true
  pools : Bank.Run.pools D P u b n C I X = true

variable {u b n C : Nat} {I X : Bank.Run.Values} {P : Bank.Run.Prices}
  {D : Bank.Run.Frame} {K : Bank.Run.Directory}

theorem checked_flag (O : Bool → Option Nat) (F : Bool → Nat → Bool)
    (i : Bool) (v : Nat) (eq : O i = some v)
    (h : (Bank.Run.compare (O false) (F false) && Bank.Run.compare (O true) (F true)) = true) :
    F i v = true := by
  rw [Bool.and_eq_true] at h
  cases i
  · have t := h.1
    rw [eq] at t
    exact t
  have t := h.2
  rw [eq] at t
  exact t

theorem checked_row (h : Checks D K P u b n C I X) (i : Bool) (a : Nat) (w : Bank.Run.State)
    (v g j : Nat) (hg : g < 29) (lo : D.field g 0 ≤ j) (hi : j-D.field g 0 < D.field g 1)
    (row : K.row n j = (a,w)) (eq : D.half n g (j-D.field g 0) i = some v) :
    Bank.Run.test P u b n C I X i a w v = true := by
  have ok := h.groups g hg
  unfold Bank.Run.group at ok
  have t := Bank.every_ok ok (j-D.field g 0) hi
  unfold Bank.Run.check at t
  rw [Nat.add_sub_of_le lo,row] at t
  exact checked_flag (D.half n g (j-D.field g 0)) (fun l => Bank.Run.test P u b n C I X l a w)
    i v eq t

theorem hit (h : Checks D K P u b n C I X) (i : Bool) (a : Nat) (w : Bank.Run.State)
    (v : Nat) (eq : D.access K n b i a w = some v) :
    Bank.Run.test P u b n C I X i a w v = true := by
  have outer {p : Prop} [Decidable p] {x : Option Nat}
      (g : (if p then x else none) = some v) : p ∧ x = some v := by
    by_cases hp : p
    · exact ⟨hp,by simpa only [if_pos hp] using g⟩
    rw [if_neg hp] at g
    contradiction
  let g := if a = 1 then w.x else 11+w.x
  let j := K.rank b a w
  unfold Bank.Run.Frame.access at eq
  rw [Bank.Run.arg_eq,Bank.Run.arg_eq] at eq
  obtain ⟨⟨hg,lo,hi,row⟩,found⟩ := outer eq
  exact checked_row h i a w v g j hg lo hi row found

theorem hit_pool (h : Checks D K P u b n C I X) (i : Bool) (k v : Nat)
    (eq : D.pooled n i k = some v) : Bank.Run.testPool P u b n C I X i k v = true := by
  have hk : k ≤ n := by
    by_cases good : k ≤ n
    · exact good
    simp [Bank.Run.Frame.pooled,Bank.Run.arg_eq,good] at eq
  have ok := h.pools
  unfold Bank.Run.pools at ok
  have t := Bank.every_ok ok k (Nat.lt_succ_of_le hk)
  exact checked_flag (fun l => D.pooled n l k) (fun l => Bank.Run.testPool P u b n C I X l k)
    i v eq t

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Wire
