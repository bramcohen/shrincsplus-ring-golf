import HeavyColumnSwap2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange


open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {I J C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype C] [Nonempty C]

theorem right_avg {A : Type} [Fintype A] (f : A → ℚ) (a : ℚ) :
    avg (fun x => f x * a) = avg f * a := by
  simp_rw [mul_comm _ a]
  exact avgTimes a f

theorem factor (e : J ↪ I) (G : (I → C) → ℚ) (H : (J → C) → ℚ)
    (stable : ∀ x y, G (put e x y) = G x) :
    avg (fun x => G x * H (x ∘ e)) = avg G * avg H := by
  let F := fun v : (I → C) × (J → C) => G v.1 * H (v.1 ∘ e)
  have eq (v : (I → C) × (J → C)) :
      F ((exchange e).symm v) = G v.1 * H v.2 := by
    change G (put e v.1 v.2) * H (put e v.1 v.2 ∘ e) = _
    rw [stable,show put e v.1 v.2 ∘ e = v.2 from funext (placed e v.1 v.2)]
  have a := avgCongr (exchange e) F
  simp only [eq] at a
  rw [avgProd,avgProd (fun v : (I → C) × (J → C) => G v.1 * H v.2)] at a
  simpa only [F,avgConst,avgTimes,right_avg] using a

theorem head_avg {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (G : (I → A) → ℚ) :
    avg (fun x : I → A × B => G (fun i => (x i).1)) = avg G := by
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => B)
  rw [avgCongr e,avgProd]
  change avg (fun a : I → A => avg (fun _ : I → B => G a)) = _
  simp only [avgConst]

#print axioms right_avg
#print axioms factor
#print axioms head_avg
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
