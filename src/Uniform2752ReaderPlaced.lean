import Uniform2752ReaderInstalledPlan
import ReaderPlaceFill2752

/-! Use actual placed tables as the completion space. The gate count
can vary with the placement, so take the dependent sum of placeIndex
on the individual fibres. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)


open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Digest (Answer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open ShrincsGolf (Query Hash SecretKey)


namespace PreparedLeaf
open _root_.Alias29.U2752.Coupled
open ReaderService.Panel


private def moveWords {M N : Finset Query} (h : M = N) :
    (Cells M → BitVec 256) ≃ (Cells N → BitVec 256) := by
  subst N
  exact Equiv.refl _

private theorem moveWords_fill {M N : Finset Query} (h : M = N) (bg : Hash)
    (w : Cells M → BitVec 256) : fillFree bg w = fillFree bg (moveWords h w) := by
  subst N
  rfl

variable {P : Type} (p : P → PreparedLeaf) (g : P → Game Answer)
    (r : P → Starts) (H : P → DigTab) (sk : P → SecretKey) (I : P → Hash)

abbrev familiesAt (i : P) :=
  Gated.families (p i).board.gates (opening (config (g i)) (r i) (H i))

abbrev backgroundAt (i : P) := (p i).board.plan.sheet.background (H i)

abbrev TablesAt (i : P) :=
  Placed (familiesAt p g r H i) (p i).board.base (backgroundAt p H i) (sk i) (I i)

abbrev Completions := Σ i, TablesAt p g r H sk I i

def outsideAt (i : P) :=
  placeT (familiesAt p g r H i) (p i).board.base (backgroundAt p H i) (sk i) (I i)

theorem same_free (i : P) :
    freeP (familiesAt p g r H i) (p i).board.base (sk i) = freeAt p sk i := by
  have e : N1 (familiesAt p g r H i) = N1 (p i).board.gates := by
    ext q
    rw [mem_N1, mem_N1]
    exact Gated.free (p i).board.gates (opening (config (g i)) (r i) (H i)) q
  unfold freeP
  rw [e] <;> rfl

variable (gd : ∀ i, GateDisj (familiesAt p g r H i) (p i).board.base)
    (fixed : ∀ i q, Gen (sk i) q → outsideAt p g r H sk I i q = I i q)

include gd in
theorem preserves_genuine (i : P) :
    ∀ q, Gen (sk i) q → outsideAt p g r H sk I i q = I i q := by
  refine hI_of_seed (familiesAt p g r H i) (p i).board.base (backgroundAt p H i) (sk i) (gd i) (I i) ?_
  intro q c hg hc
  left
  by_contra hs
  have nf := ((p i).board.plan.plain_deep hc hs).2.2
  rcases hg with ⟨s,_⟩ | ⟨_,other,_⟩
  · exact nf (.inl s)
  · exact nf (.inr other)

def placementIndex : Completions p g r H sk I ≃ Assignments (freeAt p sk) :=
  Equiv.sigmaCongrRight fun i =>
    (placeIndex (familiesAt p g r H i) (p i).board.base (backgroundAt p H i)
      (sk i) (gd i) (I i) (fixed i)).trans (moveWords (same_free p g r H sk i))

theorem original_table (c : Completions p g r H sk I) :
    c.2.val = fillFree (outsideAt p g r H sk I c.1) (placementIndex p g r H sk I gd fixed c).2 :=
  (placeIndex_read (familiesAt p g r H c.1) (p c.1).board.base (backgroundAt p H c.1)
    (sk c.1) (gd c.1) (I c.1) (fixed c.1) c.2).trans
    (moveWords_fill (same_free p g r H sk c.1) _ _)

def tableFintype [Fintype P] : Fintype (Completions p g r H sk I) :=
  Fintype.ofEquiv _ (placementIndex p g r H sk I gd fixed).symm

include gd fixed in
theorem tableNonempty [Nonempty P] : Nonempty (Completions p g r H sk I) :=
  ⟨(placementIndex p g r H sk I gd fixed).symm ⟨Classical.choice (inferInstance : Nonempty P), fun _ => 0⟩⟩

include gd fixed in
theorem placed_match [Fintype P] {q : ℕ} (lo : 4 ≤ q)
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) {B : Type}
    (read : P → Tape 4 → Hash → B) :
    Matched lo (C := fun _ => Completions p g r H sk I)
      (fun d c => read c.1 (firstFour lo d) c.2.val)
      (fun d c => read c.1 (firstFour lo d)
        ((p c.1).installed a (g c.1) (r c.1,H c.1,d) (sk c.1) c.2.val)) := by
  refine installed_match a p g r H sk (outsideAt p g r H sk I) read lo
    (fun _ => placementIndex p g r H sk I gd fixed) _ _ ?_ ?_
  · exact fun d c => congrArg (read c.1 (firstFour lo d)) (original_table p g r H sk I gd fixed c)
  · exact fun d c => congrArg (fun T => read c.1 (firstFour lo d)
      ((p c.1).installed a (g c.1) (r c.1,H c.1,d) (sk c.1) T))
      (original_table p g r H sk I gd fixed c)

include gd in
theorem match_of_gates [Fintype P] {q : ℕ} (lo : 4 ≤ q)
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) {B : Type}
    (read : P → Tape 4 → Hash → B) :
    Matched lo (C := fun _ => Completions p g r H sk I)
      (fun d c => read c.1 (firstFour lo d) c.2.val)
      (fun d c => read c.1 (firstFour lo d)
        ((p c.1).installed a (g c.1) (r c.1,H c.1,d) (sk c.1) c.2.val)) :=
  placed_match p g r H sk I gd (preserves_genuine p g r H sk I gd) lo a read

end PreparedLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
