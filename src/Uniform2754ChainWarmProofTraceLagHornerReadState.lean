import Uniform2754ChainWarmProofTraceLagHornerFix
import Uniform2754ChainWarmProofTraceLagHornerRoute
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Polynomial Finset Uniform2754.Small.Packed
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
noncomputable section

def fixed (q k y t h b a : ℕ) (rich : Bool) (s : Point) : ℕ[X] :=
  fixedState (1+X) (1+2*X) (1+4*X) ((y:ℕ[X])+2*X) ((y:ℕ[X])+4*X)
    rich b a s.i s.F h s.g s.G t (q-k-s.i-s.g-s.c) (s.c-s.C) s.C

theorem shifted (q L b a p : ℕ) (P : ℕ[X]) :
    (powerB q L^b*powerA q L^a*P).coeff (address q L p b (b+a)) = P.coeff p := by
  let j := (gap q L+(q+1))*b+gap q L*a
  rw [powerB,powerA,←pow_mul,←pow_mul,←pow_add,mul_comm _ P,
    show address q L p b (b+a)=p+j by unfold j gap address;ring]
  exact coeff_mul_X_pow P j p

theorem retained {q L k y t h p b a : ℕ} {rich : Bool} {D : Deck} {Z : Rows}
    (ok : Certifies q L rich y (q-k) D Z) (hp : p≤q) (he : b+a+(t+h)≤L) :
    ((cohort q k (restore D)).map (fun z =>
      z.2*(fixed q k y t h b a rich z.1).coeff p)).sum ≤
      limb radix (row Z t h) (address q L p b (b+a)) := by
  refine le_trans ?_ (route_bound ok hp (Nat.le_add_right b a) he)
  apply List.sum_le_sum
  rintro ⟨s,w⟩ hz
  obtain ⟨_,_,hi,hg,_⟩ := cohort_mem hz
  have bd : Below (powerB q L^b*powerA q L^a*fixed q k y t h b a rich s)
      (expandedState q L k y t h rich s) :=
    fixed_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hg
  have r := coeff bd (address q L p b (b+a))
  rw [shifted] at r
  rw [coeff_natCast_mul]
  exact Nat.mul_le_mul_left w r

#print axioms retained
