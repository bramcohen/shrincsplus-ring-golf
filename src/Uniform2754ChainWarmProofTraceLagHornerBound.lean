import Uniform2754ChainWarmProofTraceLagHornerEval
import Uniform2754ChainWarmProofTraceLagHornerEarly
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial Uniform2754.Small.Packed
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

theorem via_eval {P Q : ℕ[X]} (h : ∀ x : ℕ, P.eval x = Q.eval x) (p : ℕ) :
    P.coeff p = Q.coeff p := by
  let R := P.eval 1+Q.eval 1+1
  rw [←polynomial_limb P R (by unfold R; omega),←polynomial_limb Q R (by unfold R; omega),h]

theorem state_eval {q k y t h b a d : ℕ} {D : Deck} {s : Point} {w : ℕ}
    (hz : (s,w) ∈ cohort q k (restore D)) (hk : k ≤ q) (hn : t+b<26) (x : ℕ) :
    earlyPack x y q d (k+(t+b)) (h+a) h (fun _ v => if t=v then 1 else 0) s =
      (fixed q k y t h b a (decide (d≤1)) s).eval x := by
  obtain ⟨ek,hs,hf,hg,hc,_⟩ := cohort_mem hz
  rw [eval_fixed]
  cases s
  dsimp only at *
  subst k
  apply early_eq <;> omega

theorem eval_total {q k y t h b a d : ℕ} {D : Deck} (hk : k ≤ q) (hn : t+b<26) (x : ℕ) :
    ((cohort q k (restore D)).map (fun z =>
      z.2 * earlyPack x y q d (k+(t+b)) (h+a) h (fun _ v => if t=v then 1 else 0) z.1)).sum =
      (((cohort q k (restore D)).map (fun z =>
        (z.2:ℕ[X])*fixed q k y t h b a (decide (d≤1)) z.1)).sum).eval x := by
  rw [eval_listSum]
  simp only [List.map_map,Function.comp_def,eval_mul,eval_natCast,Nat.cast_id]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨s,w⟩ hz
  rw [state_eval hz hk hn]

theorem bound {q L k y t h p b a d : ℕ} {D : Deck} {Z : Rows} (P : ℕ[X])
    (ok : Certifies q L (decide (d≤1)) y (q-k) D Z)
    (model : ∀ x, P.eval x = ((cohort q k (restore D)).map (fun z =>
      z.2 * earlyPack x y q d (k+(t+b)) (h+a) h (fun _ v => if t=v then 1 else 0) z.1)).sum)
    (hk : k≤q) (hn : t+b<26) (hp : p≤q) (he : b+a+(t+h)≤L) :
    P.coeff p ≤ limb radix (row Z t h) (address q L p b (b+a)) := by
  have H := retained ok hp he
  rw [via_eval (fun x => (model x).trans (eval_total hk hn x)) p,←coefficient_sum]
  simpa only [coeff_natCast_mul,Nat.cast_id] using H

#print axioms bound
