import Uniform2754ChainLateProofIntervals

/-! Exact averages of one step of a ticket path. The uniform initial
owner and the first t direction bits give a contiguous interval modulo
2049. Conditioning on its endpoint leaves a fair next direction. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

theorem fiberAvg {A B : Type} [Fintype A] [Fintype B] (g : A → B) (f : B → ℚ) :
    avg (fun y => f (g y)) = ∑ s, probability (fun y => g y = s) * f s := by
  unfold probability avg
  simp_rw [div_mul_eq_mul_div,sum_mul]
  rw [←sum_div,sum_comm]
  apply congrArg (fun z : ℚ => z / Fintype.card A)
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (g y)]
  · simp [Masks.ind]
  · intro b _ ne
    simp [Masks.ind,Ne.symm ne]
  · simp

variable (k : Fin 3) {t : ℕ}

theorem siteTurn (ht : t < 46) (F : Site → Bool → ℚ) :
    avg (fun y => F ((Event.path k y).site t) (Event.turn y t)) =
      avg (fun y => (F ((Event.path k y).site t) false +
        F ((Event.path k y).site t) true) / 2) := by
  let site := fun y => (Event.path k y).site t
  have split (s : Site) (d : Bool) :
      probability (fun y => site y = s ∧ Event.turn y t = d) =
        probability (fun y => site y = s) * (1/2) := by
    have free : Exposed k t (fun y => site y = s) := by
      intro a ha m y bits ok
      exact (Wide.start k y a bits ha (by omega)).trans ok
    have h := bitAfter free ht s (fun _ e => e)
    have eq := splitTurn (fun y => site y = s) t d
    exact le_antisymm (h d) (by linarith only [eq,h (!d)])
  rw [fiberAvg (fun y => (site y,Event.turn y t)) (fun p => F p.1 p.2),
    fiberAvg site (fun s => (F s false + F s true) / 2),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  simp only [Fintype.sum_bool,Prod.mk.injEq,split]
  ring

theorem siteMean (ht : t ≤ 46) (f : Site → ℚ) :
    avg (fun y => f ((Event.path k y).site t)) =
      segment 0 (Event.width k * 2^t) f / (Event.width k * 2^t : ℚ) := by
  induction t generalizing f with
  | zero =>
    have e (y : Ticket) : (Event.path k y).site 0 = ringSite (Event.owner k y).val := by
      apply Fin.ext
      exact (Nat.mod_eq_of_lt ((Event.owner k y).isLt.trans_le
        ((Event.limits k).2.trans (by decide : 64 ≤ 2049)))).symm
    simp_rw [e]
    rw [ticketAxes k (fun u _ _ => f (ringSite u.val))]
    simp only [avgConst,pow_zero,mul_one,segment,zero_add]
    rw [avg,Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun u => f (ringSite u))]
  | succ t ih =>
    have e := siteTurn k (t:=t) (by omega) (fun s d => f (Alias29.step s d))
    simp_rw [Path.follows (Event.path k _) t]
    refine e.trans ?_
    rw [ih (by omega) (fun s => (f (Alias29.step s false) + f (Alias29.step s true))/2)]
    have scale (n : ℕ) :
        segment 0 n (fun s => (f (Alias29.step s false) + f (Alias29.step s true))/2) =
          segment 0 (2*n) f / 2 := by
      have h := expandSegment 0 n f
      simp only [mul_zero] at h
      rw [←h]
      unfold segment
      rw [sum_div]
    rw [scale,show Event.width k * 2^(t+1) = 2 * (Event.width k * 2^t) by ring,
      pow_succ]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

def copies (n : ℕ) (s : Site) := n / 2049 + if s.val < n % 2049 then 1 else 0

theorem siteLaw (ht : t < 46) (F : Site → Bool → ℚ) :
    avg (fun y => F ((Event.path k y).site t) (Event.turn y t)) =
      (∑ s, (copies (Event.width k * 2^t) s : ℚ) * ((F s false + F s true)/2)) /
        (Event.width k * 2^t : ℚ) := by
  have h (s : Site) : gapTo 0 s = s.val := by
    unfold gapTo
    omega
  rw [siteTurn k ht,siteMean k ht.le (fun s => (F s false + F s true)/2),
    sparseSegment _ _ _ univ (fun s m => (m (mem_univ s)).elim)]
  simp only [visitFormula,h,copies]

#print axioms siteLaw
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
