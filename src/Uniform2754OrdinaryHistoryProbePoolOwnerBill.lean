import Uniform2754OrdinaryHistoryProbePoolMarked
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

#print axioms BidRow.owner
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
