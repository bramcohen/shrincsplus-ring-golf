import Uniform2754ChainWarmProofTraceLagHornerState
import Uniform2754ChainWarmProofTraceLagPromote
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Polynomial Finset Uniform2754.Small.Packed
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Forward.RoundedRates.Send.Sleep
set_option maxHeartbeats 320000
set_option maxRecDepth 6000
noncomputable section

def powerA (q L : ℕ) : ℕ[X] := X^(gap q L)
def powerB (q L : ℕ) : ℕ[X] := X^(gap q L+(q+1))

def expandedState (q L k y t h : ℕ) (rich : Bool) (s : Point) : ℕ[X] :=
  state (powerA q L) (powerB q L) (1+X) (1+2*X) (1+4*X)
    ((y:ℕ[X])+2*X) ((y:ℕ[X])+4*X) rich s.i s.F h s.g s.G t (q-k-s.i-s.g-s.c) (s.c-s.C) s.C

theorem promoted_one (q L : ℕ) (rich : Bool) (x : ℕ[X]) :
    promoted q L rich 1 x =
      (if rich then (1+2*x)+x^(gap q L)*(1+x) else (1+x)+x^(gap q L)) +
        2*x^(gap q L+(q+1)) := by
  cases rich <;> simp [promoted,pow_succ] <;> ring

theorem promoted_two (q L : ℕ) (rich : Bool) (x : ℕ[X]) :
    promoted q L rich 2 x =
      (if rich then (1+4*x)+x^(gap q L)*(1+3*x) else (1+x)+x^(gap q L)) +
        4*x^(gap q L+(q+1)) := by
  cases rich <;> simp [promoted,pow_succ] <;> ring

theorem shuffle {R : Type} [CommSemiring R] (w u c m g i : R) :
    w*u*m*c*g*i = w*(i*(g*(m*(c*u)))) := by ring

theorem weak_here : Weak (1+X:ℕ[X]) (1+2*X) (1+4*X) (1+X) := Promotion.weak
theorem strong_here : Strong (1+X:ℕ[X]) (1+2*X) (1+4*X) (1+3*X) := Promotion.strong

theorem expanded_le (q L k y t h : ℕ) (rich : Bool) (s : Point) (w : ℕ)
    (hi : s.F ≤ s.i) (hf : s.F ≤ 1) (hg : s.G ≤ s.g) (hG : s.G ≤ 1) :
    Below ((w:ℕ[X])*expandedState q L k y t h rich s)
      (column q L rich (X : ℕ[X]) k y t h (s,w)) := by
  unfold expandedState
  have bound := state_bound (powerA q L) (powerB q L) (1+X) (1+2*X) (1+4*X)
    ((y:ℕ[X])+2*X) ((y:ℕ[X])+4*X) (1+X) (1+3*X) rich
    s.i s.F h s.g s.G t (q-k-s.i-s.g-s.c) (s.c-s.C) s.C hi hf hg hG weak_here strong_here
  refine trans (mulLeft bound (w:ℕ[X])) ?_
  refine ⟨0,?_⟩
  simp only [column,columnG,columnC,select,triple,promoted_one,promoted_two,gkeep,
    ordinary,powerA,powerB,add_zero]
  exact shuffle _ _ _ _ _ _

theorem route_bound {q L k y t h p b e : ℕ} {rich : Bool} {D : Deck} {Z : Rows}
    (ok : Certifies q L rich y (q-k) D Z) (hp : p≤q) (hb : b≤e) (he : e+(t+h)≤L) :
    ((cohort q k (restore D)).map (fun z =>
      ((z.2 : ℕ[X])*expandedState q L k y t h rich z.1).coeff (address q L p b e))).sum ≤
      limb radix (row Z t h) (address q L p b e) := by
  refine le_trans ?_ (source_bound ok hp hb he)
  apply List.sum_le_sum
  rintro ⟨s,w⟩ hz
  obtain ⟨_,_,hi,hg,_,hf,hG,_⟩ := cohort_mem hz
  exact coeff (expanded_le _ _ _ _ _ _ _ _ _ hi hf hg hG) _

#print axioms route_bound
