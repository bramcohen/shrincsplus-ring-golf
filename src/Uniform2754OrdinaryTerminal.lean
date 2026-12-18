import Uniform2754OrdinaryHistoryDrawOwner
import Uniform2754OrdinaryNumeric
import Uniform2754OrdinaryHistoryDrawBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}

theorem groupTerminal (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))

    (U : Finset H) (free : U ⊆ openOwners r b)
    (D : H → Path → Prop) (B : H → Option Wide.Ticket → Bool → ℚ)
    (selected : ∀ j ∈ U,Paired.History p key w (Z j) 7 (N j) (g j) →
      ∀ R ⊆ Z j,(∀ a ∈ R,D j (p a)) → ∀ o : Option Wide.Ticket,
      (∀ t,o=some t → ∀ a ∈ R,t.keeps 32 (p a) w) →
      Input p w R .pending (fun y => N j * B j o y))
    (rules : Draws.Rules) (fuel : ℕ) (sub : P ⊆ Fintype.piFinset Z)
    (marks : ∀ a ∈ P,∀ j ∈ U,D j (p (a j)))
    (Y : ∀ x : Row H 8,Menu q z b x)
    (T : ℕ → ℕ → ℚ) (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h) :
    let v := plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
    (∑ a ∈ P,laterMass rules fuel q z d m r b (p ∘ a) w U * nextBill (p ∘ a) w Y) ≤
      (∏ j,N j)*charge rules fuel q z d m r b U Y (rates U v u B) (names U v) T := by

  let L := fun j => (Z j).filter fun x => j ∈ U → D j (p x)
  have sl : ∀ j,L j ⊆ Z j := fun j => filter_subset _ _
  have ss : P ⊆ Fintype.piFinset L := by
    intro a ha
    exact Fintype.mem_piFinset.mpr fun j =>
      mem_filter.mpr ⟨Fintype.mem_piFinset.mp (sub ha) j,marks a ha j⟩
  refine restricted hu hw old sv nv sz nz sl mv mz mid next U B ?_ rules fuel ss Y T cap
  intro j hj o _ R hR hit
  refine selected j hj ?_ R (hR.trans (sl j))
    (fun a ha => (mem_filter.mp (hR ha)).2 hj) o hit
  obtain ⟨a,l⟩ := (mem_filter.mp (free hj)).2
  have one := mid j
  have two := next j
  have mm := mv j
  have bb := mz j
  unfold plainAfter afterwards at one two
  rw [a] at one two mm
  rw [l] at two bb
  exact darkOld (old j) ((sz j).trans (sv j)) (nz j) (fun x hx => (mm x (sz j hx)).1)
    (darkOld one (sz j) (nz j) bb two)
#print axioms groupTerminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
