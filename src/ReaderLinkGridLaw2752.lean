import Uniform2752ReaderPhysicalUpper
import ReaderLinkTableBound2752
import ReaderPMPhysical2752
import SignLogInstalledGridBackground2752

/-! ReaderLinkGridLaw2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2754.Images
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Alias29.U2752.Coupled (Cells)
open _root_.Uniform2752.Reader.PM
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (Tab treeKind class_cell upperTag)

variable {D F : Finset Query} (sub : F ⊆ D)
    (tree : ∀ q ∈ F, treeKind (classifyQuery q))

def treeCells : Cells F ↪ ↥D :=
  ⟨fun q => ⟨q.val, sub q.property⟩, fun _ _ h => Subtype.ext (congrArg Subtype.val h)⟩

include tree in
theorem request_ne_tree (sd : BitVec 128) (a : Address) (q : Cells F) :
    request sd a ≠ q.val := by
  have low := request_low sd a
  have tag := (class_cell (q := q.val) (.inr (tree q.val q.property))).2
  unfold upperTag at tag
  intro eq
  rw [eq] at low
  omega

section
variable (sd : BitVec 128) (cover : ∀ a, request sd a ∈ D) (r : RawTable)

include tree in
theorem tree_read (z : ↥D → BitVec 256) :
    install sd D cover r z ∘ treeCells sub = z ∘ treeCells sub :=
  funext fun j => untouched sd D cover r z _ (fun a => request_ne_tree tree sd a j)

theorem tree_off (z : ↥D → BitVec 256) (v : Cells F → BitVec 256)
    (q : ↥D) (away : ¬ ∃ j, treeCells sub j = q) :
    install sd D cover r (replaceAt (treeCells sub) z v) q =
      install sd D cover r z q := by
  by_cases h : ∃ a, select sd D cover a = q
  · obtain ⟨a,rfl⟩ := h
    unfold install
    rw [Uniform2754.Calls.Fair.fill_at, Uniform2754.Calls.Fair.fill_at]
  · have miss : ∀ a, request sd a ≠ q.val :=
      fun a eq => h ⟨a, Subtype.ext eq⟩
    rw [untouched _ _ _ _ _ q miss, untouched sd D cover r z q miss]
    exact dif_neg away

/- The retained predicate can be adaptive. Only stability from inside
the given fibre at its own fixed addresses is needed. -/
include tree in
theorem tree_flat (P : (↥D → BitVec 256) → Prop)
    (keep : ∀ f g, P f → (∀ q, (¬ ∃ j, treeCells sub j = q) → g q = f q) → P g)
    (x y : Cells F → BitVec 256) :
    (∑ z, if P (install sd D cover r z) ∧ install sd D cover r z ∘ treeCells sub = x
       then (1 : ℚ) else 0) =
    ∑ z, if P (install sd D cover r z) ∧ install sd D cover r z ∘ treeCells sub = y
       then (1 : ℚ) else 0 := by
  simp only [tree_read sub tree]
  exact flat (treeCells sub) (fun z => P (install sd D cover r z))
    (fun z hz v => keep _ _ hz (tree_off sub sd cover r z v)) x y

#print axioms request_ne_tree
#print axioms tree_read
#print axioms tree_off
#print axioms tree_flat
end

variable {Z B K W : Type}
    [Fintype Z] [Fintype B] [Fintype K] [Fintype W]
    {C : B → Type} [∀ b, Fintype (C b)] [∀ b, Nonempty (C b)]
    {R : B → K → Type} [∀ b k, Fintype (R b k)]
    (a : ∀ b k, W ≃ C b × R b k) (perm : ∀ b, K → Equiv.Perm (C b))
    (ψ : ∀ b, (↥D → BitVec 256) ≃ K × C b)
    (sd : B → BitVec 128) (cover : ∀ b i, request (sd b) i ∈ D) (r : B → RawTable)

variable (P : B → (↥D → BitVec 256) → Prop)
    (keep : ∀ b f g, P b f → (∀ q, (¬ ∃ j, treeCells sub j = q) → g q = f q) → P b g)

def tree_mark (x : Cells F → BitVec 256) (b : B) (f : ↥D → BitVec 256) : ℚ :=
  if P b f ∧ f ∘ treeCells sub = x then 1 else 0

include tree keep in
theorem tree_equal (x y : Cells F → BitVec 256) (b : B) :
    (∑ k, ∑ w, tree_mark sub P x b (grid a perm ψ sd cover r b k w)) =
      ∑ k, ∑ w, tree_mark sub P y b (grid a perm ψ sd cover r b k w) :=
  completed_equal (a b) (perm b) (ψ b)
    (fun z => tree_mark sub P x b (install (sd b) D (cover b) (r b) z))
    (fun z => tree_mark sub P y b (install (sd b) D (cover b) (r b) z))
    (tree_flat sub tree (sd b) (cover b) (r b) (P b) (keep b) x y)

include tree keep in
theorem tree_pm (index : Z ≃ B × K × W)
    (π : Z → Prop) (v : Z → Cells F → BitVec 256)
    (test : ∀ z, π z ↔ P (index z).1
      (grid a perm ψ sd cover r (index z).1 (index z).2.1 (index z).2.2))
    (read : ∀ z, π z → v z =
      grid a perm ψ sd cover r (index z).1 (index z).2.1 (index z).2.2 ∘ treeCells sub)
    (g : (Cells F → BitVec 256) → ℚ) :
    (∑ z ∈ univ.filter π, g (v z)) =
      ((univ.filter (fun z => π z ∧ v z = 0)).card : ℚ) * ∑ x, g x := by
  have split (x : Cells F → BitVec 256) :
      (∑ z, if π z ∧ v z = x then (1 : ℚ) else 0) =
      ∑ b, ∑ k, ∑ w, tree_mark sub P x b (grid a perm ψ sd cover r b k w) := by
    let G (u : B × K × W) :=
      tree_mark sub P x u.1 (grid a perm ψ sd cover r u.1 u.2.1 u.2.2)
    have e : (∑ z, if π z ∧ v z = x then (1 : ℚ) else 0) = ∑ u, G u := by
      refine Fintype.sum_equiv index _ _ fun z => ?_
      by_cases h : π z
      · simp only [G,tree_mark,← test z,h,read z h]
      · simp [G,tree_mark,← test z,h]
    simpa only [G,Fintype.sum_prod_type] using e
  apply weighted
  intro x
  rw [split x]
  calc
    _ = ∑ b, ∑ k, ∑ w, tree_mark sub P 0 b (grid a perm ψ sd cover r b k w) :=
      sum_congr rfl fun b _ => tree_equal sub tree a perm ψ sd cover r P keep x 0 b
    _ = _ := by
      rw [← split 0, ← sum_filter]
      simp

#print axioms tree_equal
#print axioms tree_pm
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
