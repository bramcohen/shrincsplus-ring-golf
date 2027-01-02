import ReaderVisibleBalance2752
import Uniform2752NonceTightTotal

/-! The fee and edge substitutions in ReaderVisibleRowTest2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log

open ShrincsGolf Finset
open Short2755.Windows (floorQ)
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.Contest (machinePrograms)
open Short2755.Primary.RootGame.Alias29.External (Game config)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame opening)
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (actionTable2752)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Ask Form live tapeAt)
open Uniform2754.Compiler.Channel Uniform2754.Compiler.Channel.Live
open ReaderService ReaderService.VisibleDesk ReaderService.MarkCapacity
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 22000
attribute [local irreducible] frame

theorem right_route_iff {sz : Sizes} (s : Snap sz) (k : IndexAt sz) :
    route s = .inr k ↔ isRow7FreeSnap s ∧ snapVisibleKey s = k := by
  rcases s with _ | ⟨⟨node,es⟩,rel⟩
  · simp [route, isRow7FreeSnap]
  cases node with
  | done b => simp [route, isRow7FreeSnap]
  | sign m cont => simp [route, isRow7FreeSnap]
  | ask q cont =>
    cases fr : (frame q).isSome <;> by_cases pad : q = padding <;>
      cases hit : (cached q es).isSome <;> by_cases form : Form q <;>
      simp [route, isRow7FreeSnap, snapVisibleKey, fr, pad, hit, form]

theorem routedFee_snapshot {sz : Sizes} (r : IndexAt sz → Fin 14) (s : Snap sz) :
    routedFee r (route s) =
      (if route s = .inl 6 then floorQ else 0) +
        (if isRow7FreeSnap s then (actionTable2752 (r (snapVisibleKey s))).fee else 0) := by
  rcases s with _ | ⟨⟨node,es⟩,rel⟩
  · simp [route, routedFee, isRow7FreeSnap, row11_fee_eq_zero]
  cases node with
  | done b => simp [route, routedFee, isRow7FreeSnap, row0_fee_eq_zero]
  | sign m cont => simp [route, routedFee, isRow7FreeSnap, row0_fee_eq_zero]
  | ask q cont =>
    cases fr : (frame q).isSome <;> by_cases pad : q = padding <;>
      cases hit : (cached q es).isSome <;> by_cases form : Form q <;>
      simp [route, routedFee, isRow7FreeSnap, snapVisibleKey, fr, pad, hit, form,
        row0_fee_eq_zero, row6_fee_eq_floorQ]

section VisibleTest
variable {q : ℕ} (a : Adversary images2752.sizes) (leaf : ReaderLeaf)
    (g : Game Answer) (u : ReaderAtom q)

local notation "pg" => machinePrograms images2752
local notation "views" => leaf.physical.walkViews pg a g u
local notation "stream" => leaf.stream pg a q g u

theorem stream_at_suffix (j : Fin (q - 4)) : stream (Suffix.idx j) = views j :=
  congrFun (leaf.physical.views_eq pg a g u) j

def fixedFeeSet : Finset (Fin (q - 4)) :=
  univ.filter fun j => route (views j) = .inl 6

theorem visible_feeTotal (r : IndexAt images2752.sizes → Fin 14) :
    feeTotal stream r =
      ((fixedFeeSet a leaf g u).card : ℚ) * floorQ +
        ∑ j ∈ row7FreeSet leaf.physical a g u,
          (actionTable2752 (r (snapVisibleKey (views j)))).fee := by
  unfold feeTotal fixedFeeSet row7FreeSet
  simp_rw [stream_at_suffix a leaf g u, routedFee_snapshot]
  rw [sum_add_distrib]
  simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]

variable {B : Type} (c : Copy images2752.sizes B (q - 4))
    (matched : c.Matches leaf.desk)
    (tree : leaf.physical.tree pg a q = c.tree)
    (tape : Panel.suffix u.2.2 = c.tape)
    (digest : u.2.1 = c.digest)
    (lookup : opening (config g) u.1 u.2.1 = c.lookup)
    (hq : 4 ≤ q) (r : IndexAt images2752.sizes → Fin 14)

include matched tree tape digest lookup hq in
private theorem funds_at_ask {j : Fin (q - 4)} {y : Query} {es : Uniform2754.Compiler.History images2752.sizes}
    (ask : Ask c.source c.tree Desk.labels j.val y es) :
    funds leaf.desk r (fun _ _ => False) stream u.2.2 (Suffix.idx j).val =
      visibleBalance r (c.entries es) := by
  obtain ⟨k,rel,path⟩ := ask
  have alive : live (c.path j.val) := by
    rw [path]
    intro b stopped
    contradiction
  simpa only [path] using
    matched_visibleFunds a leaf hq g u c matched tree tape digest lookup r (fun _ _ => False) j alive

include matched tree tape digest lookup hq in
theorem ordinary_edge_iff (k : IndexAt images2752.sizes) (w : Answer) :
    Edge leaf.desk r stream u.2.2 k w ↔
      ∃ (j : Fin (q - 4)) (y : Query) (es : Uniform2754.Compiler.History images2752.sizes),
        Ask c.source c.tree Desk.labels j.val y es ∧
        frame y = none ∧ y ≠ padding ∧ cached y es = none ∧ ¬ Form y ∧
        k = (c.entries es,y) ∧
        (actionTable2752 (r k)).k ≤ visibleBalance r (c.entries es) + 1 ∧
        (tapeAt c.tape es).toFin = w := by
  constructor
  · rintro ⟨j,⟨routeEq,afford⟩,mark⟩
    rw [stream_at_suffix a leaf g u] at routeEq
    obtain ⟨free,key⟩ := (right_route_iff (views j) k).mp routeEq
    have inFree : j ∈ row7FreeSet leaf.physical a g u :=
      mem_filter.mpr ⟨mem_univ _,free⟩
    obtain ⟨y,es,ask,fr,np,miss,nf,same,word⟩ :=
      (matched_row7FreeSet_iff a leaf g u c matched tree tape digest lookup j).mp inFree
    have fundsEq := funds_at_ask a leaf g u c matched tree tape digest lookup hq r ask
    refine ⟨j,y,es,ask,fr,np,miss,nf,key.symm.trans same,?_ ,?_⟩
    · simpa only [fundsEq] using afford
    · apply Fin.ext
      exact (congrArg BitVec.toNat word).trans (congrArg Fin.val mark)
  · rintro ⟨j,y,es,ask,fr,np,miss,nf,key,afford,word⟩
    have spec := row7Views_of_matched_ask a leaf g u c matched tree tape digest lookup j ask
    have fundsEq := funds_at_ask a leaf g u c matched tree tape digest lookup hq r ask
    have tapeEq := matched_ask_tape_word u c tape j ask
    refine ⟨j,⟨?_,?_⟩,?_⟩
    · rw [stream_at_suffix a leaf g u]
      exact (right_route_iff (views j) k).mpr ⟨spec.2.1.mpr ⟨fr,np,miss,nf⟩,spec.2.2.trans key.symm⟩
    · simpa only [fundsEq] using afford
    · apply Fin.ext
      exact (congrArg BitVec.toNat tapeEq).symm.trans (congrArg Fin.val word)

end VisibleTest

#print axioms right_route_iff
#print axioms routedFee_snapshot
#print axioms stream_at_suffix
#print axioms visible_feeTotal
#print axioms ordinary_edge_iff
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
