import Uniform2754OrdinaryHistoryProbePoolPrior
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}


omit [Fintype H] [DecidableEq X] in
theorem allOwners (v0 : Vector11) (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (_nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty) (sl : ∀ j,L j ⊆ Z j)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))
    (U : Finset H) (B : H → Option Wide.Ticket → Bool → ℚ)
    (selected : ∀ j ∈ U,∀ o : Option Wide.Ticket,(∀ t,o=some t → b j=.dark) →
      ∀ D ⊆ L j,(∀ t,o=some t → ∀ a ∈ D,t.keeps 32 (p a) w) →
      ∀ t, Law p (target (futureTargets w v0) t) D (fun y => N j * B j o y))
    (i e : Reentry.Partial.Flex.Wide.History2754.Plan H) (di : ∀ j t,i j=some t → Witness.block U r j=.plain .dark ∧ b j=.dark)
    (de : ∀ j t,e j=some t → b j=.dark) (j : H) :
    let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
    ∀ t, Qualified p (target (futureTargets w v0) t) (Wide.pairBox p L (target (futureTargets w v0) t) (i,e) j) (names U v (i,e) j)
      (fun y => N j * preciseRates U v u B (i,e) j y) := by
  intro v t
  refine ticketOwner (w:=target (futureTargets w v0) t) hu ?_
    (fun j => priorHistory v0 t (by decide : 7 ≤ 9) (old j)) sv _nv sz nz sl
    (fun j y hy => priorChoice v0 t (mv j y hy))
    (fun j y hy => priorModels v0 t le_rfl (mz j y hy))
    (fun j => priorHistory v0 t (by decide : 8 ≤ 9) (mid j))
    (fun j => priorHistory v0 t le_rfl (next j)) U B ?_ i e di de j
  · rw [targetSite v0 t w 0 (by decide)]
    exact hw
  intro k hk o dark D sub kept
  exact selected k hk o dark D sub
    (fun d hd x hx => (futureKeeps w v0 t 32 le_rfl (p x) d).mp (kept d hd x hx)) t

#print axioms allOwners
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
