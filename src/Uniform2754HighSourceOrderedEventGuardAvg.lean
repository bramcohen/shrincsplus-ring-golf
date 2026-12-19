import Uniform2754HighSourceOrderedEventGuardBase
import Uniform2754HighSourceOrderedEventTurnsIndep
/-!
The tail averaged over the target's rank (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`xr x r` : the target `x` with its last rank component replaced by `r` (route and the `Vector11` part unchanged).  The history of the helpers does not mention the target, so it is independent of `r` by construction.
`guard_avg` : `(1/255) sum_r P(history H and Guard against xr x r) <= P(history H) * (1/255) sum_r (guardVal (nuC r) nuB q c + W r)`: the model's `out[c] += val / len(G)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- The target with its rank component replaced. -/
def xr (x : Ticket) (r : Fin 255) : Ticket :=
  (x.1, Paths.splitRanks.symm ((Paths.splitRanks x.2).1, r))

theorem xr_route (x : Ticket) (r : Fin 255) : (xr x r).1 = x.1 := by unfold xr; exact rfl

theorem xr_last (x : Ticket) (r : Fin 255) : (Paths.splitRanks (xr x r).2).2 = r := by
  unfold xr
  rw [Equiv.apply_symm_apply]

theorem guard_avg (k : Fin 3) (x : Ticket) {q : ℕ} (H : Fin q → Ticket → Prop)
    (C : Finset (Fin q)) (νC : Fin 255 → Finset (Fin 3) → ℚ) (νB : Finset (Fin 3) → ℚ)
    (hPos : ∀ i, 0 < probability (H i))
    (hC0 : ∀ r s, 0 ≤ νC r s) (hC1 : ∀ r, ∑ s, νC r s = 1)
    (hB0 : ∀ s, 0 ≤ νB s) (hB1 : ∑ s, νB s = 1)
    (hleC : ∀ r, ∀ i ∈ C, ∀ s, s ≠ ∅ →
      probability (fun y => H i y ∧ atomSet k (xr x r) y = s) ≤ probability (H i) * νC r s)
    (hleB : ∀ r, ∀ i, i ∉ C → ∀ s, s ≠ ∅ →
      probability (fun y => H i y ∧ atomSet k (xr x r) y = s) ≤ probability (H i) * νB s)
    (W : Fin 255 → ℚ)
    (hX : ∀ r, probability (fun b => history H b ∧
        Guard (Event.terminal k ∘ b) (Event.terminal k (xr x r)) ∧
        ¬ Covered (fun i => atomSet k (xr x r) (b i))) ≤ probability (history H) * W r) :
    (∑ r : Fin 255, probability (fun b => history H b ∧
        Guard (Event.terminal k ∘ b) (Event.terminal k (xr x r)))) / 255 ≤
      probability (history H) *
        ((∑ r : Fin 255, (guardVal (νC r) νB q C.card + W r)) / 255) := by
  have h : ∀ r : Fin 255, probability (fun b => history H b ∧
        Guard (Event.terminal k ∘ b) (Event.terminal k (xr x r))) ≤
      probability (history H) * (guardVal (νC r) νB q C.card + W r) := fun r =>
    guard_base k (xr x r) H C (νC r) νB hPos (hC0 r) (hC1 r) hB0 hB1 (hleC r) (hleB r) (W r) (hX r)
  have h2 := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin 255))) => h r)
  rw [← Finset.mul_sum] at h2
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right h2 (by norm_num)

#print axioms guard_avg
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
