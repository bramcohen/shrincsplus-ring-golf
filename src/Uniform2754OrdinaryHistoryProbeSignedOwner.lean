import Uniform2754OrdinaryHistoryProbeSignedLast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}


omit [Fintype H] [DecidableEq X] in
theorem ticketOwner (hu : Width u) (hw : (w.site 0).val < u)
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
      Law p w D (fun y => N j * B j o y))
    (i e : Reentry.Partial.Flex.Wide.History2754.Plan H) (di : ∀ j t,i j=some t → Witness.block U r j=.plain .dark ∧ b j=.dark)
    (de : ∀ j t,e j=some t → b j=.dark) (j : H) :
    let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
    Qualified p w (Wide.pairBox p L w (i,e) j) (names U v (i,e) j)
      (fun y => N j * preciseRates U v u B (i,e) j y) := by
  intro v
  have sb : Wide.pairBox p L w (i,e) j ⊆ L j := filter_subset _ _
  have st := sb.trans (sl j)
  have last : ∀ t,e j=some t → ∀ a ∈ Wide.pairBox p L w (i,e) j,t.keeps 32 (p a) w :=
    fun t ht _ hx => (mem_filter.mp hx).2.2 t ht
  by_cases used : j ∈ U
  · simp only [names,preciseRates,if_pos used]
    exact selected j used (e j) (de j) _ sb last
  simp only [names,preciseRates,if_neg used]
  unfold v
  cases hf : i j with
  | none =>
    exact lastLaw hu hw (mid j) (sz j) (nz j) st (mz j) (next j) (e j) (de j) last
  | some t =>
    obtain ⟨a,l⟩ := di j t hf
    rw [Witness.block,if_neg used] at a
    have one := mid j
    have two := next j
    have mm := mv j
    unfold Wide.plainAfter afterwards at one two ⊢
    rw [a] at one two mm ⊢
    have model := mz j
    rw [l] at model two ⊢
    change Paired.History p key w (V j) 8 (A j) (g j) at one
    change Paired.History p key w (Z j) 9 (N j) (g j) at two
    have prev := darkOld (old j) ((sz j).trans (sv j)) (nz j)
      (fun x hx => (mm x (sz j hx)).1) (darkOld one (sz j) (nz j) model two)
    have n := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw prev)
    have hit : ∀ a ∈ Wide.pairBox p L w (i,e) j,t.keeps 28 (p a) w :=
      fun _ hx => (mem_filter.mp hx).2.1 t hf
    have h := t.load hw prev le_rfl (by decide) n st hit
    change Law p w _ (fun y =>
      N j * chain (28+t.d.val) t.j (options 8 t.j t.n) (t.rate u 7 (g j)) (e j) y)
    rw [←scaleChain]
    exact chainLaw (fromClub h) (by omega) (by omega) (Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.reaches hit) _ last


#print axioms ticketOwner
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
