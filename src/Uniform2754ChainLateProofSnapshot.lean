import Uniform2754ChainLateProofReserveMass
import Uniform2754ChainLateProofPremium
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

structure Snapshot (v : Population k n j x) where
  keep : Finset (Fin n)
  distinct : Set.InjOn (blockId v) (↑keep)
  w : ℕ
  X : ℕ
  Y : ℕ
  Z : ℕ
  tx : ℕ
  ty : ℕ
  tz : ℕ
  current : (v.C ∪ window v (j-j%4) (j+1)).card ≤ w
  x₁ : (window v (j-j%4-4) (j-j%4)).card ≤ X
  x₂ : (window v (j-j%4-8) (j-j%4-4)).card ≤ Y
  x₃ : (window v (j-j%4-12) (j-j%4-8)).card ≤ Z
  y₁ : (keep ∩ oddGap v (j-j%4-4) (j-j%4)).card ≤ tx
  y₂ : (keep ∩ oddGap v (j-j%4-8) (j-j%4-4)).card ≤ ty
  y₃ : (keep ∩ oddGap v (j-j%4-12) (j-j%4-8)).card ≤ tz

variable {v : Population k n j x}
def Snapshot.profile (a : Snapshot v) :=
  packed n (a.w+a.X+a.Y+if j%4<2 then a.Z else 0)
    ((if a.w>0 then 1 else 0)+a.tx+a.ty) (if j%4=0 then a.tz else 0)

theorem Snapshot.rates (a : Snapshot v) : (leave v a.keep).fits a.profile := by
  refine Reserve.windows _ (j-j%4) (j%4) (by omega) (by omega)
    _ _ _ _ _ _ _ a.current a.x₁ a.x₂ a.x₃ ?_ ?_ ?_ ?_
  · exact leave_single v a.keep a.distinct _ _ (by omega) (by omega)
  · rw [leave_tag]; exact a.y₁
  · rw [leave_tag]; exact a.y₂
  · rw [leave_tag]; exact a.y₃

theorem snapshots {I : Type} {h : ℕ} (hn : n ≤ 28) (hj : j < 46) (lo : 2 ≤ h)
    (hh : h ≤ 11) (last : j+h ≤ 46) (c : Fin 9)
    (s : Ticket → Finset I) (V : ∀ x, I → Population k n j x)
    (snap : ∀ x i, Snapshot (V x i)) (S : Finset Profile) (mass : Profile → ℚ)
    (cover : ∀ x b, prior k j x b → ∃ i ∈ s x, history (V x i).H b)
    (all : ∀ x, ∀ i ∈ s x, (snap x i).profile ∈ S)
    (paid : ∀ p ∈ S, Load.unitCap k * avg (fun x =>
      ∑ i ∈ (s x).filter (fun i => (snap x i).profile = p),
        probability (history (V x i).H) *
          ((∏ a, feeAt (V x i) a) / ∏ a ∈ (snap x i).keep, feeAt (V x i) a)) ≤ mass p)
    (nn : ∀ p ∈ S, 0 ≤ mass p) :
    occurrenceCost (completeClass j h hh c) k n ≤ projectedBill n j h c (total S mass k n j) := by
  refine byFundedProfile s V (fun x i => leave (V x i) (snap x i).keep)
    (fun x i => (snap x i).profile) S mass hn hj lo hh last c cover all
    (fun x i _ => (snap x i).rates) ?_ nn
  intro p hp
  simpa only [fundedPart,leave_cost] using paid p hp

#print axioms snapshots
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
