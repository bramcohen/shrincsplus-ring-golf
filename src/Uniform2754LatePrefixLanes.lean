import Uniform2754LatePrefixDecode
import Uniform2754LatePrefixCompatible

/-! Identify the final follower and release sets directly from the
last observed date. The signed displacement uses the release frame. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

open Batch Return.OrbitBill

theorem read_active (hit : i ∈ active k x y tr (j+1)) :
    decode k x y tr i = .follow := by
  change readLane k j x (y i) (observed k x y tr (j+1) i) = _
  rw [final_active hit]
  have same : together k x (y i) (j+1) := (mem_active.mp hit).2
  simp [readLane,same]

theorem read_off (off : i ∉ active k x y tr (j+1)) :
    let r := observed k x y tr (j+1) i
    decode k x y tr i = if r = 0 then .unused else
      .gone r (displacement (releaseFrame (Event.path k x) j r) ((Event.path k (y i)).site r)) := by
  have ne : ¬together k x (y i) (observed k x y tr (j+1) i) :=
    lastObs_off (C:=central k x y i) (L:=logAt tr i) (t:=j+1) (mt mem_active.mpr off)
  change readLane k j x (y i) (observed k x y tr (j+1) i) = _
  simp only [readLane,if_neg ne]

theorem decoded_C (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) :
    (decode k x y tr).C = active k x y tr (j+1) := by
  ext u
  by_cases h : u ∈ active k x y tr (j+1)
  · simp [Pat.C,read_active h,h]
  · simp [Pat.C,read_off h,h]; split <;> simp

theorem decoded_R :
    i ∈ (decode k x y tr).R ↔ i ∉ active k x y tr (j+1) ∧ 0 < observed k x y tr (j+1) i := by
  by_cases h : i ∈ active k x y tr (j+1)
  · simp [Pat.R,read_active h,h]
  simp only [Pat.R,mem_filter,mem_univ,true_and,read_off h]
  split <;> simp_all [Nat.pos_iff_ne_zero]

theorem decoded_lane (legal : Legal k x y tr) (hit : i ∈ (decode k x y tr).R) :
    let r := observed k x y tr (j+1) i
    (decode k x y tr).r i = r ∧ (decode k x y tr).d i = signedGap k x (y i) j r ∧
      gap k x (y i) r ≠ 0 := by
  obtain ⟨off,pos⟩ := decoded_R.mp hit
  obtain ⟨u,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have ne : ¬central k x y i (observed k x y tr (j+1) i) :=
    lastObs_off (C:=central k x y i) (L:=logAt tr i) (t:=j+1) (mt mem_active.mpr off)
  obtain ⟨small,site⟩ := touched_gap legal (final_touch eq).2
  have bd := (signed_abs k x (y i) j (u+1)).trans_le small
  have disp := displacement_eq (by omega) (by omega) (signed_site j site)
  rw [eq] at ne
  have nz := mt (centered_lift small site).mpr ne
  simp [Pat.r,Pat.d,read_off off,eq,disp,nz]

#print axioms decoded_C
#print axioms decoded_lane
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
