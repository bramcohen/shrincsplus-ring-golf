import Uniform2754OrderedAnchorStop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Paired.Forest (fixedCell patchCore)
open Reentry.Paired.Forest.Single.Native


namespace Stopping
open Close

variable (B : ℕ) (s : Vector11) (z : Core k)
local notation "A" => Close.anchor 35 B z s

def picked (F : Ticket → ℚ) (P : Ticket → Prop) :=
  ∑ r, if P (Close.anchor 35 B z s r) then F (Close.anchor 35 B z s r) else 0

theorem halfSet (d n : ℕ) (F : Ticket → ℚ) (hi : 35+1+n < 44) :
    2 * picked B s z F (pattern 35 d (n+1)) = picked B s z (fun r => F (setAt 35 d n r)) (pattern 35 d n) := by
  have h : 35+1+n < 46 := by omega
  have succ (r : Ticket) : pattern 35 d (n+1) r ↔
      pattern 35 d n r ∧ (Event.turn r (35+1+n) = Event.turn r 35 ↔ n=d) := by
    exact ⟨fun q => ⟨fun i hi => q i (by omega),q n (by omega)⟩,
      fun q i hi => if a : i=n then a.symm ▸ q.2 else q.1 i (by omega)⟩
  let p := (involutiveToggle (35+1+n) h).toPerm
  unfold picked
  rw [two_mul]
  conv_lhs => lhs; rw [←Equiv.sum_comp p (fun r => if pattern 35 d (n+1) (A r) then F (A r) else 0)]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  let r := A y
  have small : pattern 35 d n (toggle (35+1+n) h r) ↔ pattern 35 d n r := by
    unfold pattern
    apply forall_congr'
    intro b
    apply forall_congr'
    intro hb
    rw [toggleTurn,toggleTurn,if_neg (by omega),if_neg (by omega)]
  rw [show p y = toggle _ h y from rfl,anchorToggle (by omega) hi]
  simp only [←show r = A y from rfl]
  change (if pattern 35 d (n+1) (toggle _ h r) then F (toggle _ h r) else 0) + _ = _
  simp only [setAt,dif_pos h,succ,small,toggleTurn,if_pos,if_neg (by omega : 35+1+n ≠ 35)]
  by_cases a : n=d <;> cases Event.turn r (35+1+n) <;> cases Event.turn r 35 <;> simp [a]

theorem resample (d n : ℕ) (F : Ticket → ℚ) (h : 35+1+n ≤ 44) :
    (2:ℚ)^n * picked B s z F (pattern 35 d n) = ∑ r, F (force 35 d n (A r)) := by
  induction n generalizing F with
  | zero => simp [picked,pattern,force]
  | succ n ih =>
    rw [pow_succ,mul_assoc,halfSet B s z d n F (by omega)]
    exact ih _ (by omega)

theorem anchored (g : ℕ) (F : Ticket → ℚ) (h : g ≤ 8) :
    avg (fun r => ∑ d ∈ range (g+1), F (force 35 d (len g d) (A r)) / 2^(len g d)) =
      avg (fun r => F (A r)) := by
  have aux (d : ℕ) : avg (fun r => F (force 35 d (len g d) (A r))) / 2^(len g d) =
      avg (fun r => if accepts 35 g d (A r) then F (A r) else 0) := by
    unfold avg
    rw [←resample B s z _ _ F (by unfold len;omega),picked,div_right_comm,mul_div_cancel_left₀ _ (by positivity)]
    rfl
  have swap : ∀ f : ℕ → Ticket → ℚ,
      avg (fun r => ∑ d ∈ range (g+1), f d r / 2^(len g d)) =
      ∑ d ∈ range (g+1), avg (f d) / 2^(len g d) := by
    intro f
    unfold avg
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun d _ => by rw [←sum_div,div_right_comm]
  rw [swap (fun d r => F (force 35 d (len g d) (A r)))]
  simp_rw [aux,avg]
  rw [←sum_div,sum_comm]
  refine congrArg (fun v : ℚ => v / Fintype.card Ticket) ?_
  apply sum_congr rfl
  intro r _
  obtain ⟨d,hd,a⟩ := someStop 35 g (A r)
  rw [sum_eq_single_of_mem d hd,if_pos a]
  intro e he ne
  exact if_neg fun b => ne (uniqueStop (Nat.le_of_lt_succ (mem_range.mp he))
    (Nat.le_of_lt_succ (mem_range.mp hd)) b a)
#print axioms anchored
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
