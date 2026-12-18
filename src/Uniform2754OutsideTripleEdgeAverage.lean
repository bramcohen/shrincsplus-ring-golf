import Uniform2754OutsideTripleEdgeRefresh
import Uniform2754HighSourcePartition
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Terminal
open Contacts Batch Finset Uniform2754.HighSource
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
variable {a N n : ℕ} {k : Fin 3}

def terminalEvent (k : Fin 3) (u : Bucket n × Ticket) :=
  Guard (Event.terminal k ∘ u.1) (Event.terminal k u.2)

theorem terminalAverage (h : a+N=46) (u : Bucket n × Ticket) :
    avg (fun v : Fresh n N => Masks.ind (terminalEvent k (newDraw a u v))) ≤ n * tariff N := by
  let B (i : Bits N) (v : Bid) := Event.terminal k (putRank (Wide.replace u.2 a i) v)
  let A (j : Fin n) (v : Bid) := Event.terminal k (putRank (u.1 j) v)
  have loc (i : Bits N) (v : Bid) :
      (B i v).leaf.val = Reentry.endpoint ((Event.path k u.2).site a).val N i := by
    have leaf (w : Path) (g : GuardWord) : (endAt w g).leaf=(w.site 46) := by
      change step (step (w.site 44) (w.dir 44)) (w.dir 45) = w.site (45+1)
      rw [w.follows 45,w.follows 44]
    unfold B Event.terminal
    rw [leaf,putSite]
    rw [←h,position,Wide.start k u.2 a i le_rfl (by omega),Wide.extract k u.2 a i h.le]
    rfl
  have price := suffix loc (fun i v => putWord _ _) A (fun j v => putWord _ _)
  rw [Fintype.card_fin] at price
  rw [avgProd]
  simp_rw [avgProd (B:=Bits N)]
  exact price

theorem averaged {P Q : Bucket n × Ticket → Prop} (h : a+N=46)
    (necessary : ∀ u, P u → terminalEvent k u)
    (retained : ∀ u (v : Fresh n N), P (newDraw a u v) → Q u) :
    probability P ≤ (n * tariff N) * probability Q := by
  unfold probability
  rw [average k h.le (fun u => Masks.ind (P u)),←avgTimes]
  apply avgMono
  intro u
  by_cases t : Q u
  · rw [show Masks.ind (Q u)=1 from if_pos t,mul_one]
    refine le_trans ?_ (terminalAverage (k:=k) h u)
    apply avgMono
    intro v
    unfold Masks.ind
    split
    next z => rw [if_pos (necessary _ z)]
    next => exact ite_nonneg zero_le_one le_rfl
  · have no (v : Fresh n N) : ¬ P (newDraw a u v) := fun z => t (retained _ v z)
    simp [Masks.ind,t,no,avg]

#print axioms averaged
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Terminal
