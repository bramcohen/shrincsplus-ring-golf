import Uniform2752FinalPHistoryCardV2
import Uniform2752QuietCnt44
import Uniform2752QuietInject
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
