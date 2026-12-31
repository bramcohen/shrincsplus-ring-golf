import Uniform2754ChainRimCook
import WarmCook2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem factorial_eq (n : ℕ) : WarmAction2752.fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [WarmAction2752.fact, Nat.factorial_succ, ih]

theorem splitWeight (m : ℕ) : roundUp m 1 m.factorial = WarmAction2752.weight m := by
  unfold roundUp precision WarmAction2752.weight
  rw [factorial_eq, Nat.shiftLeft_eq, one_mul, mul_one, pow_mul]

theorem drawWeight (r v : ℕ) : roundUp 1 (min v r) r = WarmAction2752.price r v := by
  unfold roundUp precision WarmAction2752.price
  rw [Nat.shiftLeft_eq, pow_one, min_comm v r, Nat.mul_comm (2^32)]

theorem iter_eq (V : NOp) (X : Tickets) (m : ℕ) : many V X m = V^[m] X := by
  induction m with
  | zero => rfl
  | succ m ih => rw [many, ih, Function.iterate_succ_apply']

theorem pushed (x : WarmRaw2752.Mode) (f : WarmDemand2752.Level) (X : Tickets) (m : ℕ) :
    many (WarmRep2752.Inc x f) X m = WarmCook2752.applyN x f m X := by
  rw [iter_eq]
  induction m generalizing X with
  | zero => rfl
  | succ m ih => rw [WarmCook2752.applyN, Function.iterate_succ_apply, ih]

theorem splitTerms (x : WarmRaw2752.Mode) (h : WarmDemand2752.Level) (r : ℕ) (u : ℕ → Tickets) (j n : ℕ) :
    WarmCook2752.terms x h r u j n = ∑ i ∈ range n,
      chargeN (roundUp (j+i) 1 (j+i).factorial)
        (many (WarmRep2752.Inc x h) (u (r-(j+i)*h.v)) (j+i)) := by
  induction n generalizing j with
  | zero => rw [WarmCook2752.terms, sum_range_zero]; rfl
  | succ n ih =>
    rw [WarmCook2752.terms, ih, sum_range_succ']
    simp only [Nat.add_zero, Nat.add_right_comm j 1, Nat.add_assoc, splitWeight, pushed]
    rfl

theorem drawTerms (x : WarmRaw2752.Mode) (r : ℕ) (u : ℕ → Tickets) (V : ℕ → NOp)
    (fs : List WarmDemand2752.Level) (distinct : (fs.map WarmDemand2752.Level.v).Nodup)
    (ok : ∀ f ∈ fs, V f.v = WarmRep2752.Inc x f) :
    WarmCook2752.draw x r u fs =
      ∑ v ∈ (fs.map WarmDemand2752.Level.v).toFinset, chargeN (roundUp 1 (min v r) r) (V v (u (r-v))) := by
  induction fs with
  | nil => simp only [WarmCook2752.draw, List.map_nil, List.toFinset_nil, sum_empty]; rfl
  | cons f fs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [WarmCook2752.draw, List.map_cons, List.toFinset_cons,
        sum_insert (by simpa using distinct.1), drawWeight, ok f (by simp),
        ih distinct.2 (fun g hg => ok g (List.mem_cons_of_mem _ hg))]
    rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
