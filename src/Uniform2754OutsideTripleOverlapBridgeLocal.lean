import Uniform2754OutsideTripleOverlapBridgeRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Bridge
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 22000
variable {k : Fin 3} {s t u v b n : ℕ} {i : Fin n} {r : Ticket} {W : Bucket n → ℚ}

theorem rateEq (lu : 9 ≤ u) (hu : u ≤ 11) (lv : 9 ≤ v) (hv : v ≤ 11) :
    (↑(ceiling (2^u) * ceiling (2^v)) : ℚ) / ↑(2^(u+v)/2049 : ℕ) =
      1/((2:ℚ)^(u+v-11)-1) := by
  interval_cases u <;> interval_cases v <;> norm_num [ceiling]

theorem shortLocal (hb : b ≤ 1) (lo : 9 ≤ u) (hi : u ≤ 11)
    (eq : t+1=s+u) (endp : t+10+b ≤ 44) (nn : ∀ a,0 ≤ W a)
    (ok : ∀ a x y, fixed k s (u+(9+b)) x y → W (update a i x) = W (update a i y)) :
    Repair.Local k t r W i (0,b) (1/((2:ℚ)^(u+b-2)-1)) := by
  intro a
  rw [show u+b-2 = u+(9+b)-11 by omega,←rateEq lo hi (by omega) (by omega)]
  refine price (s:=s) (k:=k) (by omega) (by omega) _ ?_ _ (fun _ => nn _) (ok a)
  intro x y hx hy
  rw [←eq]
  exact FrameOf.siteUnique hx.2.2 hy.2.2

#print axioms shortLocal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Bridge
