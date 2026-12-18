import Uniform2754ChainOrderedProofNative44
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


namespace Close
open Reentry.Paired.Forest (patchCore)

def paintStrip (a : ℕ) (z : Bits d) (s : Bits 44) : Bits 44 :=
  fun i => if h : a ≤ i.val ∧ i.val < a+d then z ⟨i.val-a,by omega⟩ else s i

theorem turnReplace (x : Ticket) (a : ℕ) (z : Bits d) (i : ℕ) (hi : i<46) :
    Event.turn (Wide.replace x a z) i =
    if h : a ≤ i ∧ i < a+d then z ⟨i-a,by omega⟩ else Event.turn x i := by
  change (Wide.draw (Wide.replace x a z)).2.1 ⟨i,hi⟩=_
  rw [Wide.replace,Equiv.apply_symm_apply];rfl

theorem sampleReplace (x : Ticket) (a : ℕ) (z : Bits d) (hi : a+d≤44) :
    draw k (Wide.replace x a z)=
      (((draw k x).1.1,paintStrip a z (draw k x).1.2),(draw k x).2) := by
  change Reentry.sample k (Wide.replace x a z)=_
  unfold Reentry.sample
  have eq : Event.owner k (Wide.replace x a z)=Event.owner k x :=
    Fin.ext (congrArg (fun y : Fin 64 => y.val % Event.width k) (Wide.owner x a z))
  rw [eq,Wide.ranks,Wide.owner,turnReplace _ _ _ 44 (by decide),
    turnReplace _ _ _ 45 (by decide),dif_neg (by omega),dif_neg (by omega)]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  exact turnReplace _ _ _ _ (by omega)

theorem anchorRepaint (x : Ticket) (j B : ℕ) (s : Vector11) (z : Core k) (b : Bits d)
    (hi : j+1+d ≤ 44) :
    anchor j B z s (Wide.replace x (j+1) b) =
      Wide.replace (anchor j B z s x) (j+1) b := by
  apply (draw k).injective
  simp only [anchor,activeTicket,sampleReplace _ _ _ hi,Equiv.apply_symm_apply,patchCore]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  simp only [paintStrip]
  split_ifs <;> first | rfl | omega

def flipStrip (s : Bits 44) : Bits 44 := fun i => if 36=i.val then !(s i) else s i

theorem sampleToggle (x : Ticket) :
    draw k (toggle 36 (by decide) x)=
      (((draw k x).1.1,flipStrip (draw k x).1.2),(draw k x).2) := by
  change Reentry.sample k (toggle 36 (by decide) x)=_
  unfold Reentry.sample
  rw [toggleTurn _ _ _ 44,toggleTurn _ _ _ 45,if_neg (by decide),if_neg (by decide)]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  exact toggleTurn .. 

theorem anchorToggle (x : Ticket) (B : ℕ) (s : Vector11) (z : Core k) :
    anchor 35 B z s (toggle 36 (by decide) x) =
      toggle 36 (by decide) (anchor 35 B z s x) := by
  apply (draw k).injective
  simp only [anchor,activeTicket,sampleToggle,Equiv.apply_symm_apply,patchCore]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  simp only [flipStrip]
  split_ifs <;> first | rfl | omega

theorem targetMean (B : ℕ) (s : Vector11) (z : Core k) (F : Ticket → ℚ) :
    avg (fun x => F (anchor 35 B z s x)) =
      avg (fun x => (∑ t,F (fixed36 (anchor 35 B z s x) t))/2) := by
  have q (y : Ticket) : (∑ t,F (fixed36 y t))= F y + F (toggle 36 (by decide) y) := by
    by_cases e : Event.turn y 36=Event.turn y 35 <;>
      simp [Fintype.sum_bool,fixed36,force,setAt,e,add_comm]
  simp_rw [q,←anchorToggle]
  have h := Equiv.sum_comp (involutiveToggle 36 (by decide)).toPerm (fun x => F (anchor 35 B z s x))
  change (∑ x, F (anchor 35 B z s (toggle 36 (by decide) x))) = _ at h
  unfold avg
  rw [←sum_div,sum_add_distrib,h]
  ring
#print axioms targetMean
#print axioms anchorRepaint
end Close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
