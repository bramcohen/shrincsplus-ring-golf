import Uniform2754OrdinaryHistoryTimedRestricted
import Uniform2754OrdinaryHistoryOmitWhole
import Uniform2754OrdinaryComputed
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

theorem timedTerminal (hu : Width u) (hw : (w.site 0).val < u)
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
      (∏ j,N j)*charge rules fuel q z d m r b U Y (timedRates U v u B) (names U v) T := by

  let L := fun j => (Z j).filter fun x => j ∈ U → D j (p x)
  have sl : ∀ j,L j ⊆ Z j := fun j => filter_subset _ _
  have ss : P ⊆ Fintype.piFinset L := by
    intro a ha
    exact Fintype.mem_piFinset.mpr fun j =>
      mem_filter.mpr ⟨Fintype.mem_piFinset.mp (sub ha) j,marks a ha j⟩
  refine timedRestricted hu hw old sv nv sz nz sl mv mz mid next U B ?_ rules fuel ss Y T cap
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
#print axioms timedTerminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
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


open Discount (Selection)
def timedQuote (q z u : ℕ) (d : Fin 4) (m : Paired.Mask) (g : H → Status)
    (r : H → Choice) (b : H → Run) (s : Selection) (T : ℕ → ℕ → ℚ)
    (cost : CostOfHit) (root : CostOfRoot) : Terminal H :=
  fun y A f =>
    let U := match y with
      | none => A
      | some j => insert j A
    let B := fun j => if y=some j then root u (g j) d else cost u (g j) d y.isSome (f j)
    let v := plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
    charge s.early s.fuel7 q z d m r b U
      (fun x => Draws.retain8 q z b x s.late s.fuel8 [0,1,2,3])
      (timedRates U v u B) (names U v) T

theorem timedQuoted (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))


    (cost : CostOfHit) (root : CostOfRoot)
    (sc : ∀ j,Paired.History p key w (Z j) 7 (N j) (g j) →
      ∀ far n,0 < n → ∀ R ⊆ Z j,(∀ a ∈ R,atScore (p a) w d far n) →
      ∀ o : Option Wide.Ticket,(∀ t,o=some t → ∀ a ∈ R,t.keeps 32 (p a) w) →
      Input p w R .pending (fun y => N j * cost u (g j) d far n o y))
    (rt : ∀ j,Paired.History p key w (Z j) 7 (N j) (g j) →
      ∀ R ⊆ Z j,(∀ a ∈ R,markAt (p a) w (28+d.val) 0 0) →
      ∀ o : Option Wide.Ticket,(∀ t,o=some t → ∀ a ∈ R,t.keeps 32 (p a) w) →
      Input p w R .pending (fun y => N j * root u (g j) d o y))
    (s : Selection) (T : ℕ → ℕ → ℚ) (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h) :
    totalBill s.early s.fuel7 q z d m r b (fun a : H → X => p ∘ a) w s.first s.depth
      (fun x => Draws.retain8 q z b x s.late s.fuel8 [0,1,2,3]) (Fintype.piFinset Z) ≤
    (∏ j,N j) * numerical q z d r b s (timedQuote q z u d m g r b s T cost root) := by
  refine numericalBound _ _ _ _ _ ?_ ?_
  · intro _ U W f h
    have free : U ⊆ openOwners r b := subset_union_right.trans h.free
    refine timedTerminal hu hw old sv nv sz nz mv mz mid next U free
      (fun j a => atScore a w d false (f j)) (fun j => cost u (g j) d false (f j))
      (fun j hj old => sc j old false _ (h.positive j hj)) s.early s.fuel7 h.subset
      (fun a ha j hj => h.hit a ha j hj) _ T cap
  intro y hy _ U W f h
  have free : insert y U ⊆ openOwners r b :=
    insert_subset hy ((subset_union_right.trans h.free).trans (erase_subset ..))
  let D := fun j a => if y=j then markAt a w (28+d.val) 0 0 else atScore a w d true (f j)
  let B := fun j => if some y=some j then root u (g j) d else cost u (g j) d true (f j)
  refine timedTerminal hu hw old sv nv sz nz mv mz mid next (insert y U) free D B ?_
    s.early s.fuel7 (h.subset.trans (filter_subset _ _)) ?_ _ T cap
  · intro j hj prev
    by_cases eq : y=j
    · simp only [D,B,if_pos eq,if_pos (congrArg some eq)]
      exact rt j prev
    simp only [D,B,Option.some.injEq,if_neg eq]
    exact sc j prev true _ (h.positive j ((mem_insert.mp hj).resolve_left (Ne.symm eq)))
  intro a ha j hj
  by_cases e : y=j
  · subst j
    simp only [D,if_true]
    exact (mem_filter.mp (h.subset ha)).2
  rw [show D j (p (a j)) = atScore (p (a j)) w d true (f j) from if_neg e]
  exact h.hit a ha j ((mem_insert.mp hj).resolve_left (Ne.symm e))
#print axioms timedQuoted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Cover PhysicalRanks Finset Paired Paths Batch Partial Partial.Flex Partial.Flex.Wide
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Discount (Selection)
open Repeated (numerical timedQuote timedScore timedRoot)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

def timedComputed (choose : Guide) : Costs :=
  fun k n d m g r b =>
    let s := choose k n d m g r b
    max 0 (numerical n (cap n) d r b s
      (timedQuote n (cap n) (Event.width k) d m g r b s table8 timedScore timedRoot))

theorem timedComputedPrices (choose : Guide) : priced (timedComputed choose) := by
  intro k n low high d
  refine ⟨fun _ _ _ _ => le_max_left ..,?_⟩
  intro c m S M g old r V A prior sv nv mv mid b avail Z N sz nz mz next
  let s := choose k n d m g r b
  have hu := widthOK k
  have hw : ((routeOf k c).site 0).val < Event.width k := c.1.isLt
  have nn (j) : 0 ≤ N j :=
    (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (next j))
  refine ⟨s,?_⟩
  unfold timedComputed
  dsimp only
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (prod_nonneg fun j _ => nn j))
  unfold Discount.requested
  refine Repeated.timedQuoted hu hw old sv nv sz nz mv mz mid next timedScore timedRoot ?_ ?_
    s table8 (fun _ _ _ => le_rfl)
  · intro j prev far score _ R sub marks o hit
    exact Repeated.timedScoreInput hu hw prev sub marks o hit
  intro j prev R sub marks o hit
  exact Repeated.timedRootInput hu hw prev sub marks o hit

theorem timedWhole (choose : Guide) :
    smallBill deepRate ≤ tableCost (fourLayers (timedComputed choose)) + tableCost otherLayers :=
  wholeBill _ (timedComputedPrices choose)
theorem timed26 (choose : Guide) {x y : ℚ}
    (new : tableCost (keptLayers (timedComputed choose) 26) ≤ x/10^6)
    (rest : tableCost otherLayers ≤ y/10^6) :
    smallBill deepRate ≤ (x+y+123/1000)/10^6 := by
  have h := retainedWhole _ (timedComputedPrices choose) 26 (by norm_num : (1:ℚ) ≤ 1664)
  rw [add_div,add_div]
  exact h.trans (add_le_add (add_le_add new rest) error26)
#print axioms timedWhole
#print axioms timed26
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
