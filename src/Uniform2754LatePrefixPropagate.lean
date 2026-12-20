import Uniform2754LatePrefixBackward

/-! A local cover and a one-step inequality on every nonnegative
continuation suffice for the complete rational recurrence. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
structure RouteLaw (price : Price) (r : Row) (a h m : ℕ) (C : Type) (charge : C → ℚ) (cap : C → (State → ℚ) → ℚ) where
  valid : ℕ → C → Prop
  finish : ∀ u, valid (r.last+1) u → charge u ≤ cap u (terminal r a h m)
  split : ∀ t ≤ r.last, ∀ u, valid t u → ∃ l : List (C),
    (∀ v ∈ l, valid (t+1) v) ∧
    charge u ≤ (l.map charge).sum ∧
    ∀ f : State → ℚ, (∀ z, 0 ≤ f z) →
      (l.map fun v => cap v f).sum ≤ cap u (step price r t f)

variable {C : Type} {charge : C → ℚ} {cap : C → (State → ℚ) → ℚ}
variable {price : Price} {r : Row} {a h m : ℕ}

theorem RouteLaw.propagate (L : RouteLaw price r a h m C charge cap)
    (F : ℕ → State → ℚ) (nn : ∀ t z, 0 ≤ F t z)
    (endAt : F (r.last+1) = terminal r a h m)
    (next : ∀ t ≤ r.last, F t = step price r t (F (t+1)))
    {t : ℕ} (ht : t ≤ r.last+1) (u : C) (valid : L.valid t u) :
    charge u ≤ cap u (F t) := by
  induction ht using Nat.decreasingInduction generalizing u with
  | self =>
    rw [endAt]
    exact L.finish u valid
  | of_succ t le ih =>
    have lt : t ≤ r.last := by omega
    obtain ⟨l,good,cover,budget⟩ := L.split t lt u valid
    have sum : (l.map charge).sum ≤ (l.map fun v => cap v (F (t+1))).sum := by
      apply List.sum_le_sum
      intro v hv
      exact ih v (good v hv)
    rw [next t lt]
    exact cover.trans (sum.trans (budget (F (t+1)) (nn _)))

theorem RouteLaw.bound (L : RouteLaw price r a h m C charge cap) {t : ℕ} (ht : t ≤ r.last+1)
    (u : C) (valid : L.valid t u) : charge u ≤ cap u (future price r a h m t) :=
  L.propagate (future price r a h m) (fun t => back_nn price r a h m (r.last+1-t))
    (by rw [future,Nat.sub_self,back]) (fun _ => future_step price r a h m) ht u valid

#print axioms RouteLaw.bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
