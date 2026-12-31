import PaidRetryMoment
namespace Alias29.SignRetry.PaidLoop
open ShrincsGolf Alias29.Contest Finset
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
structure Access (S X : Type) where
 ready : Nat → Nat → S → X → Prop
 free : Nat → Nat → S → X → X → Prop
namespace Access
variable {S X A Y : Type} (a : Access S X) (p : X → PaidLoop S A)
 (V : Nat → Nat → S → ℝ)
def Prefix (n k : Nat) (s : S) (W : X → ℝ) : Prop :=
 (∀ x, 0 ≤ W x) ∧ ∀ x, W x ≠ 0 →
  a.ready n k s x ∧ ∀ y, a.free n k s x y → W y = W x
inductive Next (k : Nat) : Decision S → Nat → S → Prop
 | skip (t : S) : Next k (.skip t) (k+1) t
 | retry (t : S) : Next k (.retry t) k t
def Moves : Prop :=
 ∀ n k s x, a.ready (n+1) (k+1) s x → ∀ b l t,
   Next k ((p x).visit n k s b) l t →
    a.ready n l t x ∧ ∀ y, a.free n l t x y →
     a.free (n+1) (k+1) s x y ∧
     (p y).visit n k s b = (p x).visit n k s b ∧
     (p y).charge n k s b = (p x).charge n k s b
def Start (fuel slots : Nat) : Prop :=
 ∀ x, a.ready fuel slots (p x).start x ∧
   ∀ y, a.free fuel slots (p x).start x y →
     (p y).start = (p x).start ∧ (p y).setup = (p x).setup
variable [Fintype X] [Fintype A]
def Paid : Prop :=
 ∀ n k s W, a.Prefix (n+1) (k+1) s W →
   (𝔼 x, W x * (p x).stepPrice V n k s) ≤ (𝔼 x, W x) * V (n+1) (k+1) s
structure Bound : Prop where
 empty : ∀ k s x, a.ready 0 k s x → 1 ≤ V 0 k s
 stop : ∀ n s x, a.ready n 0 s x → 1 ≤ V n 0 s
 moves : a.Moves p
 paid : a.Paid p V
variable [Nonempty A]
end Access
end
end Alias29.SignRetry.PaidLoop
