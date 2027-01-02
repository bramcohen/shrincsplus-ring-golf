import Uniform2754OrdinaryHistoryProbePoolPrior
import Uniform2754OrdinaryHistoryProbeSeamScore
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
section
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
end

section
variable {X : Type} {p : X → Path} {w : Path} {s : Status} {u : ℕ} {key : X → Fin u}
    {T Z D : Finset X} {M N : ℚ} {B : Option Wide.Ticket → Bool → ℚ}

def SelectedGroup (p : X → Path) (w : Path) (T : Finset X) (u : ℕ) (s : Status) (M N : ℚ)
    (B : Option Wide.Ticket → Bool → ℚ) :=
  ∃ d : Fin 4, ((∀ a ∈ T,markAt (p a) w (28+d.val) 0 0) ∧
      ∀ o y,N * B o y = M * rootRate u s d o y) ∨
    (∃ far n,(∀ a ∈ T,scoreHit (p a) w d far n) ∧
      ∀ o y,N * B o y = M * scoreRate u s d far n o y)

theorem selectedGroup (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 M s) (sub : T ⊆ Z)
    (group : SelectedGroup p w T u s M N B)
    (o : Option Wide.Ticket) (hs : D ⊆ T) (hit : ∀ t,o=some t → ∀ a ∈ D,t.keeps 32 (p a) w)
    (v0 : Vector11) (t : SampleIndex) :
    Law p (target (futureTargets w v0) t) D (fun y => N * B o y) := by
  have width : ((target (futureTargets w v0) t).site 0).val < u := by
    rw [targetSite v0 t w _ (by decide)];exact hw
  have h := priorHistory v0 t (by decide : 7 ≤ 9) old
  have pay : ∀ g,o=some g → ∀ a ∈ D,g.keeps 32 (p a) (target (futureTargets w v0) t) :=
    fun g hg a ha => (futureKeeps w v0 t 32 le_rfl (p a) g).mpr (hit g hg a ha)
  obtain ⟨d,group⟩ := group
  have f : Reentry.Partial.frame (target (futureTargets w v0) t) (28+d.val) =
      Reentry.Partial.frame w (28+d.val) := by
    rw [Reentry.Partial.frame,Reentry.Partial.frame,Sibling,Sibling,
       targetSite v0 t w _ (by omega),targetDir v0 t w _ (by omega)]
  rcases group with ⟨g,c⟩|⟨far,n,g,c⟩
  · simp only [c]
    apply lawRoot hu width h (hs.trans sub) _ o pay
    intro a ha
    simpa only [markAt,f] using g a (hs ha)
  simp only [c]
  apply lawScore hu width h (hs.trans sub) _ o pay
  intro a ha
  simpa only [scoreHit,Full2754.Positive.stripHit,markAt,f] using g a (hs ha)
end

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}


omit [Fintype H] [DecidableEq X] in
theorem markedOwners (v0 : Vector11) (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (_nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty) (sl : ∀ j,L j ⊆ Z j)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))
    (U : Finset H) (B : H → Option Wide.Ticket → Bool → ℚ)
    (selected : ∀ j ∈ U,SelectedGroup p w (L j) u (g j) (M j) (N j) (B j))
    (i e : Reentry.Partial.Flex.Wide.History2754.Plan H) (di : ∀ j t,i j=some t → Witness.block U r j=.plain .dark ∧ b j=.dark)
    (de : ∀ j t,e j=some t → b j=.dark) (j : H) :
    let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
    ∀ t, Qualified p (target (futureTargets w v0) t) (Wide.pairBox p L (target (futureTargets w v0) t) (i,e) j) (names U v (i,e) j)
      (fun y => N j * preciseRates U v u B (i,e) j y) := by
  exact allOwners v0 hu hw old sv _nv sz nz sl mv mz mid next U B
    (fun j hj o _ _ hs hit => selectedGroup hu hw (old j) ((sl j).trans ((sz j).trans (sv j)))
      (selected j hj) o hs hit v0) i e di de j

#print axioms markedOwners
omit [Fintype H] [DecidableEq X] in
def BidRow.owner {I : Type} (v0 : Vector11) (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (_nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty) (sl : ∀ j,L j ⊆ Z j)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))
    (U : Finset H) (B : H → Option Wide.Ticket → Bool → ℚ)
    (selected : ∀ j ∈ U,SelectedGroup p w (L j) u (g j) (M j) (N j) (B j))
    (o : I → Wide.Bids H)
    (di : ∀ x j t,(o x).1 j=some t → Witness.block U r j=.plain .dark ∧ b j=.dark)
    (de : ∀ x j t,(o x).2 j=some t → b j=.dark) (j : H)
    (T : Finset I) (pay : I → ℚ) (low : ∀ x ∈ T,0 ≤ pay x)
    (mass : I → ℚ)
    (away : ∀ x,let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
      (names U v (o x) j).live=false)
    (major : ∀ x,let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
      N j * preciseRates U v u B (o x) j false ≤ mass x) :
    BidRow I p w v0 :=
  let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
  BidRow.ofBox L o j T pay low (fun x y => N j * preciseRates U v u B (o x) j y)
    (fun x => names U v (o x) j) away
    (fun t x => markedOwners v0 hu hw old sv _nv sz nz sl mv mz mid next U B selected
      (o x).1 (o x).2 (di x) (de x) j t) mass major
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
