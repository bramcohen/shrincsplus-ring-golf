import Uniform2754ChainOrderedProofNative36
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
def flipStrip (u : ℕ) (s : Bits 44) : Bits 44 := fun i => if u=i.val then !(s i) else s i

theorem sampleToggle {u : ℕ} (_lo : 36 ≤ u) (hi : u < 44) (x : Ticket) :
    draw k (toggle u (by omega) x)=
      (((draw k x).1.1,flipStrip u (draw k x).1.2),(draw k x).2) := by
  change Reentry.sample k (toggle u (by omega) x)=_
  unfold Reentry.sample
  rw [toggleTurn _ _ _ 44,toggleTurn _ _ _ 45,if_neg (by omega),if_neg (by omega)]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  exact toggleTurn ..

theorem anchorToggle {u : ℕ} (lo : 36 ≤ u) (hi : u < 44) (x : Ticket) (B : ℕ) (s : Vector11) (z : Core k) :
    Close.anchor 35 B z s (toggle u (by omega) x) =
      toggle u (by omega) (Close.anchor 35 B z s x) := by
  apply (draw k).injective
  simp only [Close.anchor,activeTicket,sampleToggle lo hi,Equiv.apply_symm_apply,patchCore]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  simp only [flipStrip]
  split_ifs <;> first | rfl | omega
def clearTail (x : Ticket) := Wide.replace x 36 (fun _ : Fin 8 => false)

theorem clearToggle {u : ℕ} (lo : 36 ≤ u) (hi : u < 44) (x : Ticket) :
    clearTail (toggle u (by omega) x) = clearTail x := by
  apply (draw 0).injective
  simp only [clearTail,sampleReplace _ _ _ (by decide : 36+8≤44),sampleToggle lo hi]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  simp only [paintStrip,flipStrip]
  split_ifs <;> first | rfl | omega

theorem clearForce (d t : ℕ) (h : t ≤ 8) (x : Ticket) :
    clearTail (force 35 d t x) = clearTail x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [force,setAt,dif_pos (by omega : 35+1+t<46)]
    split
    · exact ih (by omega)
    rw [clearToggle (by omega) (by omega),ih (by omega)]
#print axioms clearForce
#print axioms anchorToggle
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
