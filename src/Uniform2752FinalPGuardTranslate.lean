import Alias29ContactsSaturation
import Alias29ContactsMix

/-!
# Translation of the fraction law (`fraction_translate`)

A target end at site `x` with every helper law shifted by `x` gives the same law for the
fraction as the target at site `0` with the unshifted helper laws:

* `guardLift`: `Guard` is invariant under adding `x` to the site of every end
  (`Masks.splitGuard` and `suppliesAdd`).
* `fillShift`: `fill x a p s = fill 0 a p (s - x)`.
* `translate`: for any `Φ : ℚ → ℚ` and helper laws `w : H → Site → ℚ`,
  `E_{draws (w (· - x))} Φ(pass (realize x)) = E_{draws w} Φ(pass (realize 0))`.

No hypotheses: the statements hold for every `x`, `w` and `Φ`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts Contacts.Masks
open scoped Classical
noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

/-- `Guard` is invariant under translating every end by `x`. -/
theorem guardLift {H' : Type} (x : Site) (a : H' → End) (b : End) :
    Guard (fun h => liftBy x (a h)) (liftBy x b) ↔ Guard a b := by
  rw [Masks.splitGuard,Masks.splitGuard]
  exact forall_congr' fun i => exists_congr fun h => suppliesAdd x (a h) b i

theorem fillShift (x : Site) (a p : ℚ) (s : Site) : fill x a p s = fill 0 a p (s - x) := by
  unfold fill regions
  have e1 : (s = x) ↔ (s - x = 0) := sub_eq_zero.symm
  have e2 : (s ∈ shifts.image (fun d => x+d)) ↔ (s - x ∈ shifts.image (fun d => 0+d)) := by
    simp only [mem_image, zero_add]
    constructor
    · rintro ⟨d,m,rfl⟩; exact ⟨d,m,by abel⟩
    · rintro ⟨d,m,e⟩; exact ⟨d,m,by rw [e]; abel⟩
  have e3 : (s = x+1) ↔ (s - x = 0+1) := by
    rw [zero_add]; constructor
    · rintro rfl; abel
    · intro e; rw [← e]; abel
  simp only [e1, e2, e3]

/-- Translating the target and every helper by `x` leaves any functional of the fraction. -/
theorem translate (x : Site) (w : H → Site → ℚ) (Φ : ℚ → ℚ) :
    Masks.average (draws (fun h s => w h (s - x))) decode
      (fun g => Φ (Masks.pass uniform (realize x) g)) =
    Masks.average (draws w) decode (fun g => Φ (Masks.pass uniform (realize 0) g)) := by
  unfold Masks.average
  let e : (H → Site × Column) ≃ (H → Site × Column) :=
    ⟨fun t h => (x + (t h).1, (t h).2), fun t h => ((t h).1 - x, (t h).2),
      fun t => by funext h; show ((x + (t h).1) - x, (t h).2) = t h; rw [add_sub_cancel_left],
      fun t => by funext h; show (x + ((t h).1 - x), (t h).2) = t h; rw [add_sub_cancel]⟩
  refine (Fintype.sum_equiv e _ _ fun t => ?_).symm
  have hd : (∏ h, draws (fun h s => w h (s - x)) h (e t h)) = ∏ h, draws w h (t h) := by
    refine prod_congr rfl fun h _ => ?_
    change perColumn (fun s => w h (s - x)) (x + (t h).1, (t h).2) = perColumn (w h) (t h)
    unfold perColumn
    dsimp only
    rw [add_sub_cancel_left]
  have hp : Masks.pass uniform (realize x) (fun h => decode h (e t h)) =
      Masks.pass uniform (realize 0) (fun h => decode h (t h)) := by
    unfold Masks.pass
    refine sum_congr rfl fun i _ => ?_
    have a : (fun h => decode h (e t h)) = (fun h => liftBy x (decode h (t h))) := by
      funext h; rfl
    have b : realize x i = liftBy x (realize 0 i) := by
      unfold liftBy realize; rw [add_zero]
    rw [a, b]
    refine congrArg (uniform i * ·) ?_
    unfold Masks.ind
    exact if_congr (guardLift x _ _) rfl rfl
  rw [hd]
  beta_reduce
  rw [hp]

end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
