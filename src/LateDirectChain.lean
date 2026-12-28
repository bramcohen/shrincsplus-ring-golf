import LateDirectCarry
import LateDirectCaps

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
open Numeric Numeric.Lookup _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

structure Tape where
  marker : ℕ
  slots : ℕ → SparseBound
  bill : ℕ → Page

namespace Tape

def full (T : Tape) (n b : ℕ) := pull n b (Numeric.Lookup.marked T.marker (T.slots b))

def short (T : Tape) (R : Numeric.Lookup.Rates) (u n b : ℕ) :=
  again R (sharedWidth u b) b n (T.bill b) (T.full n (b+1)) (T.slots b)

def bound (T : Tape) (u n b : ℕ) := threshold (sharedWidth u b) b n T.marker

def scan (u n : ℕ) (I : ℕ → Page) : ℕ → Page
  | 0 => zero
  | d+1 =>
    let b := 10-d
    let v := sharedWidth u b
    advance v b n (Direct.deck v b) (I b) (scan u n I d)

def truePage (u n : ℕ) (I : ℕ → Page) (b : ℕ) := scan u n I (11-b)

structure Sound (T : Tape) (R : Numeric.Lookup.Rates) (u n : ℕ) (I : ℕ → Page) : Prop where
  order : ∀ b, 1 ≤ b → b ≤ 10 → Ordered n (I b)
  free : ∀ b, 1 ≤ b → b ≤ 10 → Free (I b)
  early : ∀ b, 1 ≤ b → b ≤ 7 → ∀ i a w, (I b).fine i a w = 0
  upper : ∀ b, 1 ≤ b → b ≤ 10 → PageBelow n (I b) (T.bill b)
  tests : ∀ b, 1 ≤ b → b ≤ 10 →
    Passed R (sharedWidth u b) b n (T.bound u n (b+1)) (T.bill b)
      (T.short R u n (b+1)) (T.slots b)

variable {R : Numeric.Lookup.Rates} {u n : ℕ} {I : ℕ → Page} {T : Tape}

theorem width (hu : Width u) (b : ℕ) : Width (sharedWidth u b) := by
  unfold sharedWidth
  split
  · exact Or.inl rfl
  exact hu

theorem exact_step (u n : ℕ) (I : ℕ → Page) (b : ℕ) (hb : b ≤ 10) :
    truePage u n I b = advance (sharedWidth u b) b n (Direct.deck (sharedWidth u b) b)
      (I b) (truePage u n I (b+1)) := by
  unfold truePage
  rw [show 11-b=10-b+1 by omega, scan,show 10-(10-b)=b by omega,
    show 11-(b+1)=10-b by omega]

theorem shared (u n : ℕ) (I : ℕ → Page) :
    SharedUpper u n (sharedDeck Direct.deck u) I (truePage u n I) := by
  intro b hb
  rw [exact_step u n I b hb]
  exact ⟨fun _ _ _ _ => le_rfl,fun _ _ _ => le_rfl⟩

theorem views (val : Numeric.Lookup.Valid R) (hu : Width u) (hn : n ≤ 28) (h : T.Sound R u n I)
    (d : ℕ) (hd : d ≤ 10) :
    Views n T.marker (T.bound u n (11-d)) (truePage u n I (11-d))
      (T.full n (11-d)) (T.short R u n (11-d)) := by
  induction d with
  | zero =>
    have z : pad n zero = zero := by
      simp [pad,zero]
    change Views _ _ _ zero _ _
    constructor
    · exact fun _ _ _ _ _ _ _ => le_rfl
    · exact fun _ _ _ _ _ => rfl
    · rw [z]
      exact ⟨fun _ _ _ => Or.inl (Nat.zero_le _),fun _ _ => Or.inl (Nat.zero_le _)⟩
    rw [z]
    exact ⟨fun _ _ _ => Or.inl (Nat.zero_le _),fun _ _ => Or.inl (Nat.zero_le _)⟩
  | succ d ih =>
    let b := 10-d
    have lo : 1 ≤ b := by omega
    have hi : b ≤ 10 := by omega
    have prev := ih (by omega)
    rw [show 11-d=b+1 by omega] at prev
    rw [show 11-(d+1)=b by omega,exact_step u n I b hi]
    exact gather val (width hu b) hn (by omega) (by omega) prev (h.order b lo hi)
      (h.free b lo hi) (h.early b lo) (h.upper b lo hi) (h.tests b lo hi)

end Tape
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
