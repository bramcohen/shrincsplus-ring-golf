import Uniform2752FinalPHistoryCardV2
import Uniform2752QuietCnt44
import Uniform2752QuietInject

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): thirty-seventh and last step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1;
the survivor link of `Uniform2752FinalPHistoryCardV2`, which was a named hypothesis there).
Statement first. `quietSurvivorLink k : QuietSurvivorLink k`, i.e. for every `z` and every `S` with `QuietHistory k z 11 S`,
`S.card ≤ darkSurvivorsMax (Event.width k) (7 - k.val)`.
Proof: `inject_le` applied to `routeOf k` with key `Prod.fst` (`canonical` gives equal start and equal directions imply equality),
with the `.dark` blocks `4 * b'`, `b' < 11`, read as silence at each of the `44` steps, then `sum_cntSil_le` for
`u = Event.width k = 16 * 2^k`, `a = 7 - k`, `u * 2^a = 2048`.
`quietHistoryCard_eleven_proved`: `quietHistoryCard_eleven` with the link discharged.
The hypotheses are jointly satisfiable (for example `S` a single quiet helper). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths
open scoped Classical BigOperators NNRat
noncomputable section

theorem eventWidth_cert : ∀ k : Fin 3, Event.width k * 2 ^ (7 - k.val) = 2048 := by
  decide

theorem quietSurvivorLink (k : Fin 3) : QuietSurvivorLink k := by
  intro z S hQ
  obtain ⟨_, hsp, hmem⟩ := hQ
  have hA := Reentry.canonical k
  have hkey : ∀ x y : Reentry.Core k, (Reentry.routeOf k x).site 0 = (Reentry.routeOf k y).site 0 →
      x.1 = y.1 := by
    intro x y h
    have h1 := hA.1 x
    have h2 := hA.1 y
    rw [h] at h1
    exact Fin.ext (h1.symm.trans h2)
  have hext : ∀ x y : Reentry.Core k, (Reentry.routeOf k x).site 0 = (Reentry.routeOf k y).site 0 →
      (∀ i, i < 44 → (Reentry.routeOf k x).dir i = (Reentry.routeOf k y).dir i) → x = y :=
    fun x y h hd => hA.2 x y (hkey x y h) hd
  have hw : ((fromRoute (Reentry.coreWord k z)).site 0).val = z.1.val := hA.1 z
  have hmain := Reentry.inject_le (Reentry.routeOf k) (Prod.fst : Reentry.Core k → Fin (Event.width k))
    S (Event.width k) (fromRoute (Reentry.coreWord k z)) hsp hkey hext
    (fun x _ => by
      rw [hA.1 x]
      exact x.1.isLt)
    (fun x hx => by
      refine ⟨?_, fun s hs => ?_⟩
      · rw [hA.1 x, hw]
        intro h
        exact (hmem x hx).1 (Fin.ext h)
      · have hm := (hmem x hx).2.2 (s / 4) (by omega)
        have h3 : Reentry.event (Reentry.routeOf k x) (fromRoute (Reentry.coreWord k z))
            (4 * (s / 4) + s % 4) = .silent := hm.2 (s % 4) (by omega)
        have e : 4 * (s / 4) + s % 4 = s := by omega
        rw [e] at h3
        exact h3)
  rw [hw] at hmain
  exact hmain.trans (Reentry.sum_cntSil_le z.1.val _ (Event.width k) (7 - k.val) z.1.isLt
    (eventWidth_cert k))

theorem quietHistoryCard_eleven_proved (k : Fin 3)
    (z : Reentry.Core k) (S : Finset (Reentry.Core k))
    (hQ : QuietHistory k z 11 S) :
    (S.card : ℚ≥0) ≤ (39 / 40 : ℚ≥0) * ((Event.width k - 1 : ℕ) : ℚ≥0) * (2 : ℚ≥0) ^ 44 :=
  quietHistoryCard_eleven k (quietSurvivorLink k) z S hQ

#print axioms quietSurvivorLink
#print axioms quietHistoryCard_eleven_proved
end
end Uniform2754.ChainDetailed.Product
