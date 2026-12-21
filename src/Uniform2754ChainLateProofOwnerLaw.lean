import Uniform2754ChainLateProofSiteLaw

/-! Exact site law for paths starting at a specified initial owner. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable (k : Fin 3) {t : ℕ}

theorem startTurn (ht : t < 46) (F : Site → Site → Bool → ℚ) :
    avg (fun y => F ((Event.path k y).site 0) ((Event.path k y).site t) (Event.turn y t)) =
    avg (fun y => (F ((Event.path k y).site 0) ((Event.path k y).site t) false +
      F ((Event.path k y).site 0) ((Event.path k y).site t) true) / 2) := by
  let site := fun y => ((Event.path k y).site 0,(Event.path k y).site t)
  have split (s : Site × Site) (d : Bool) :
      probability (fun y => site y = s ∧ Event.turn y t = d) =
        probability (fun y => site y = s) * (1/2) := by
    have free : Exposed k t (fun y => site y = s) := by
      intro a ha m y bits ok
      exact (Prod.ext (Wide.start k y a bits (Nat.zero_le _) (by omega))
        (Wide.start k y a bits ha (by omega))).trans ok
    have h := bitAfter free ht s.2 (fun _ e => congrArg Prod.snd e)
    have eq := splitTurn (fun y => site y = s) t d
    exact le_antisymm (h d) (by linarith only [eq,h (!d)])
  rw [fiberAvg (fun y => (site y,Event.turn y t)) (fun p => F p.1.1 p.1.2 p.2),
    fiberAvg site (fun s => (F s.1 s.2 false + F s.1 s.2 true) / 2),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  simp only [Fintype.sum_bool,Prod.mk.injEq,split]
  ring

theorem startMean (ht : t ≤ 46) (a : Fin (Event.width k)) (f : Site → ℚ) :
    avg (fun y => if (Event.path k y).site 0 = ringSite a.val then
      f ((Event.path k y).site t) else 0) =
      segment (a.val * 2^t) (2^t) f / (Event.width k * 2^t : ℚ) := by
  induction t generalizing f with
  | zero =>
    have e (y : Ticket) : (Event.path k y).site 0 = ringSite (Event.owner k y).val := by
      apply Fin.ext
      exact (Nat.mod_eq_of_lt ((Event.owner k y).isLt.trans_le
        ((Event.limits k).2.trans (by decide : 64 ≤ 2049)))).symm
    have eq (b : Fin (Event.width k)) : ringSite b.val = ringSite a.val ↔ b = a := by
      have lt (c : Fin (Event.width k)) := c.isLt.trans_le
        ((Event.limits k).2.trans (by decide : 64 ≤ 2049))
      rw [Fin.ext_iff,Fin.ext_iff (a:=b)]
      simp only [ringSite,Nat.mod_eq_of_lt (lt a),Nat.mod_eq_of_lt (lt b)]
    simp_rw [e,eq]
    rw [ticketAxes k (fun u _ _ => if u = a then f (ringSite u.val) else 0)]
    simp only [avgConst,pow_zero,mul_one,segment,range_one,sum_singleton,add_zero]
    simp [avg]
  | succ t ih =>
    have step := startTurn k (t:=t) (by omega)
      (fun u s d => if u = ringSite a.val then f (Alias29.step s d) else 0)
    simp_rw [Path.follows (Event.path k _) t]
    refine step.trans ?_
    let g := fun s => (f (Alias29.step s false) + f (Alias29.step s true))/2
    have avgStep (u s : Site) :
        ((if u = ringSite a.val then f (Alias29.step s false) else 0) +
        (if u = ringSite a.val then f (Alias29.step s true) else 0))/2 =
        if u = ringSite a.val then g s else 0 := by
      by_cases h : u = ringSite a.val <;> simp [h,g]
    simp_rw [avgStep]
    rw [ih (by omega) g]
    have scale (l n : ℕ) : segment l n g = segment (2*l) (2*n) f / 2 := by
      rw [←expandSegment]
      unfold segment g
      rw [sum_div]
    rw [scale,show a.val * 2^(t+1) = 2 * (a.val * 2^t) by ring,
      show (2:ℕ)^(t+1) = 2 * 2^t by ring, pow_succ]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

#print axioms startMean
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
