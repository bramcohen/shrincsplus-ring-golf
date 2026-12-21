import Uniform2754OrderedLawStop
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


namespace Patched

def target (j B : ℕ) (z : Core k) (s : Vector11) (x r : Ticket) :=
  activeTicket k (patchCore (j+1) z (draw k r).1) B s x

theorem commute {u : ℕ} (lo : j+1 ≤ u) (hi : u < 44)
    (B : ℕ) (s : Vector11) (z : Core k) (x r : Ticket) :
    target j B z s x (toggle u (by omega) r) =
      toggle u (by omega) (target j B z s x r) := by
  apply (draw k).injective
  have changeBit (v : Ticket) : draw k (toggle u (by omega) v) =
      (((draw k v).1.1,flipStrip u (draw k v).1.2),(draw k v).2) := by
    change Reentry.sample k (toggle u (by omega) v)=_
    unfold Reentry.sample
    rw [toggleTurn _ _ _ 44,toggleTurn _ _ _ 45,if_neg (by omega),if_neg (by omega)]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i
    exact toggleTurn ..
  simp only [target,activeTicket,changeBit,Equiv.apply_symm_apply,patchCore]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  simp only [flipStrip]
  split_ifs <;> first | rfl | omega

variable (j B : ℕ) (s : Vector11) (z : Core k) (x : Ticket)
local notation "A" => target j B z s x

def picked (F : Ticket → ℚ) (P : Ticket → Prop) :=
  ∑ r, if P (target j B z s x r) then F (target j B z s x r) else 0

theorem halfSet (d n : ℕ) (F : Ticket → ℚ) (hi : j+1+n < 44) :
    2 * picked j B s z x F (pattern j d (n+1)) = picked j B s z x (fun r => F (setAt j d n r)) (pattern j d n) := by
  have h : j+1+n < 46 := by omega
  have succ (r : Ticket) : pattern j d (n+1) r ↔
      pattern j d n r ∧ (Event.turn r (j+1+n) = Event.turn r j ↔ n=d) := by
    exact ⟨fun q => ⟨fun i hi => q i (by omega),q n (by omega)⟩,
      fun q i hi => if a : i=n then a.symm ▸ q.2 else q.1 i (by omega)⟩
  let p := (involutiveToggle (j+1+n) h).toPerm
  unfold picked
  rw [two_mul]
  conv_lhs => lhs; rw [←Equiv.sum_comp p (fun r => if pattern j d (n+1) (A r) then F (A r) else 0)]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  let r := A y
  have small : pattern j d n (toggle (j+1+n) h r) ↔ pattern j d n r := by
    unfold pattern
    apply forall_congr'
    intro b
    apply forall_congr'
    intro hb
    rw [toggleTurn,toggleTurn,if_neg (by omega),if_neg (by omega)]
  rw [show p y = toggle _ h y from rfl,commute (by omega) hi]
  simp only [←show r = A y from rfl]
  change (if pattern j d (n+1) (toggle _ h r) then F (toggle _ h r) else 0) + _ = _
  simp only [setAt,dif_pos h,succ,small,toggleTurn,if_pos,if_neg (by omega : j+1+n ≠ j)]
  by_cases a : n=d <;> cases Event.turn r (j+1+n) <;> cases Event.turn r j <;> simp [a]

theorem resample (d n : ℕ) (F : Ticket → ℚ) (h : j+1+n ≤ 44) :
    (2:ℚ)^n * picked j B s z x F (pattern j d n) = ∑ r, F (force j d n (A r)) := by
  induction n generalizing F with
  | zero => simp [picked,pattern,force]
  | succ n ih =>
    rw [pow_succ,mul_assoc,halfSet j B s z x d n F (by omega)]
    exact ih _ (by omega)

theorem anchored (g : ℕ) (F : Ticket → ℚ) (top : j+1+g ≤ 44) :
    avg (fun r => ∑ d ∈ range (g+1), F (force j d (len g d) (A r)) / 2^(len g d)) =
      avg (fun r => F (A r)) := by
  have aux (d : ℕ) : avg (fun r => F (force j d (len g d) (A r))) / 2^(len g d) =
      avg (fun r => if accepts j g d (A r) then F (A r) else 0) := by
    unfold avg
    rw [←resample j B s z x _ _ F (by unfold len;omega),picked,div_right_comm,mul_div_cancel_left₀ _ (by positivity)]
    rfl
  have swap : ∀ f : ℕ → Ticket → ℚ,
      avg (fun r => ∑ d ∈ range (g+1), f d r / 2^(len g d)) =
      ∑ d ∈ range (g+1), avg (f d) / 2^(len g d) := by
    intro f
    unfold avg
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun d _ => by rw [←sum_div,div_right_comm]
  rw [swap (fun d r => F (force j d (len g d) (A r)))]
  simp_rw [aux,avg]
  rw [←sum_div,sum_comm]
  refine congrArg (fun v : ℚ => v / Fintype.card Ticket) ?_
  apply sum_congr rfl
  intro r _
  obtain ⟨d,hd,a⟩ := someStop j g (A r)
  rw [sum_eq_single_of_mem d hd,if_pos a]
  intro e he ne
  exact if_neg fun b => ne (uniqueStop (Nat.le_of_lt_succ (mem_range.mp he))
    (Nat.le_of_lt_succ (mem_range.mp hd)) b a)
#print axioms anchored
end Patched
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
