import Uniform2754ChainDetailedRoot

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart; A40 7.1): the bridge between an `H`-tuple of `Paired.Status`
(Alias29ContactsPairStatus 7) at block `j` and the mixed state `Mix.State`
(Uniform2754ChainCompactMixRoute 8), through the landed `kind` (Uniform2754ChainHistoryFlow 15)
and `ChainDetailed.state` (Uniform2754ChainDetailed 15).
* `statusToMix j g := ChainDetailed.state (fun h => kind j (g h))`.
* `statusToMix_root`: at block 0 the root group of a subset `K` maps to `start K.card`
  (`ChainDetailed.atRoot`, Uniform2754ChainDetailedRoot 14).
* `OrdStatus j`: the finite carrier of the ordinary statuses at block `j`
  (`none` = centered, `some (inl ())` = pending, `some (inr (a, i, r2))` = released at block
  `a < j`, slot `i < 4`, radius 2 if `r2` else 1, marked); `OrdStatus.toStatus`;
  `OrdStatus.ordinary` (`toStatus` is ordinary, Uniform2754ChainHistoryProfile 45);
  `card_OrdStatus : card (OrdStatus j) = 2 + 8 * j`.
The hypotheses are jointly satisfiable: the statements have none beyond `j` and `K`. -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section

/-- Direct map from an `H`-tuple of `Paired.Status` at block `j` to `Mix.State`. -/
def statusToMix {H : Type} [Fintype H] [DecidableEq H] (j : ℕ) (g : H → Paired.Status) :
    Mix.State :=
  ChainDetailed.state (fun h => kind j (g h))

theorem statusToMix_root {H : Type} [Fintype H] [DecidableEq H] (K : Finset H) :
    statusToMix 0 (Paired.rootGroup K) = ChainDetailed.start K.card :=
  ChainDetailed.atRoot K

abbrev OrdStatus (j : ℕ) : Type := Option (Unit ⊕ (Fin j × Fin 4 × Bool))

def OrdStatus.toStatus {j : ℕ} : OrdStatus j → Paired.Status
  | none => .centered
  | some (Sum.inl ()) => .pending
  | some (Sum.inr (a, i, r2)) => .released a.val i.val (if r2 then 2 else 1) true

theorem OrdStatus.ordinary {j : ℕ} (o : OrdStatus j) :
    Paired.ChainHistory.ordinary o.toStatus := by
  cases o with
  | none => trivial
  | some s =>
    cases s with
    | inl _ => trivial
    | inr p =>
      rcases p with ⟨a, i, r2⟩
      cases r2 <;> simp [OrdStatus.toStatus, Paired.ChainHistory.ordinary]

theorem card_OrdStatus (j : ℕ) : Fintype.card (OrdStatus j) = 2 + 8 * j := by
  simp [OrdStatus] <;> omega

#print axioms statusToMix_root
#print axioms OrdStatus.ordinary
#print axioms card_OrdStatus
end
end Uniform2754.ChainDetailed.Product
