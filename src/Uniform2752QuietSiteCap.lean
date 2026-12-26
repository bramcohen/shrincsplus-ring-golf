import Alias29ContactsDraw
import Alias29ContactsInitial

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the quiet row of the guard table of `docs/reduction/Uniform2754WorkerThreeQuiet.md` §3
("Quiet sets: with the root excluded, the number of complete strings ending at one site is at most `N / 2048` by `initialGuard`",
`N = (u - 1) * 2^44`).
Statement first. `endpoint_route`: `endpoint x.1.val 44 x.2 = ((routeOf k x).site 44).val` for a core `x`.
`quiet_site_cap`: for every set `S` of cores whose roots all differ from `z.1`, every `r < 2049`:
`(S.filter (fun x => ((routeOf k x).site 44).val = r)).card * 2048 ≤ (Event.width k - 1) * 2^44`.
The hypotheses are jointly satisfiable (for example `S = ∅`, or one helper off the root of `z`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem endpoint_route (k : Fin 3) (x : Core k) :
    endpoint x.1.val 44 x.2 = ((routeOf k x).site 44).val := by
  have hp : ((routeOf k x).site 44).val =
      (((routeOf k x).site 0).val * 2 ^ 44 + encode 44 (read (routeOf k x) 0 44)) % 2049 :=
    position (routeOf k x) 0 44
  have h0 : ((routeOf k x).site 0).val = x.1.val := (canonical k).1 x
  have hrd : read (routeOf k x) 0 44 = x.2 := by
    funext i
    show (routeOf k x).dir (0 + i.val) = x.2 i
    simp only [routeOf, zero_add, dif_pos i.isLt, Fin.eta]
  rw [h0, hrd] at hp
  exact hp.symm

theorem quiet_site_cap (k : Fin 3) (z : Core k) (S : Finset (Core k))
    (hne : ∀ x ∈ S, x.1 ≠ z.1) (r : ℕ) (hr : r < 2049) :
    (S.filter (fun x => ((routeOf k x).site 44).val = r)).card * 2048 ≤
      (Event.width k - 1) * 2 ^ 44 := by
  have hc : (S.filter (fun x => ((routeOf k x).site 44).val = r)).card ≤
      (firstFiber (Event.width k) 44 z.1.val r).card := by
    refine Finset.card_le_card (fun x hx => ?_)
    obtain ⟨hxS, hxr⟩ := Finset.mem_filter.mp hx
    unfold firstFiber
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro h
      exact hne x hxS (Fin.ext h)
    · rw [endpoint_route k x]
      exact hxr
  exact (Nat.mul_le_mul_right 2048 hc).trans (initialGuard (widthOK k) z.1.isLt hr)

#print axioms endpoint_route
#print axioms quiet_site_cap
end Short2755.Primary.RootGame.Alias29.Reentry
