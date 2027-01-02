import ReaderVisibleRowTest2752

/-! The local row test and loss identity of ReaderOrdinaryAllocation2752.md. -/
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
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Ask Form tapeAt)
open Uniform2754.Compiler.Channel Uniform2754.Compiler.Channel.Live
open ReaderService ReaderService.VisibleDesk ReaderService.MarkCapacity
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000

variable {q : ℕ} {I B C : Type}
    (a : Adversary images2752.sizes) (leaf : B → ReaderLeaf) (tag : I → B)
    (game : I → Game Answer) (atom : I → ReaderAtom q)

local notation "pg" => machinePrograms images2752
local notation "Key" => B × ReaderLeaf.DeskKey

def copyFreeSet (i : I) : Finset (Fin (q - 4)) :=
  row7FreeSet (leaf (tag i)).physical a (game i) (atom i)

def copyVisibleKey (i : I) (j : Fin (q - 4)) : Key :=
  (tag i,snapVisibleKey ((leaf (tag i)).physical.walkViews pg a (game i) (atom i) j))

def visibleCopyCost (row : Key → Fin 14) (i : I) : ℚ :=
  ((fixedFeeSet a (leaf (tag i)) (game i) (atom i)).card : ℚ) * floorQ +
    ∑ j ∈ copyFreeSet a leaf tag game atom i,
      (actionTable2752 (row (copyVisibleKey a leaf tag game atom i j))).fee

def ordinaryMarkEdge (copies : I → Copy images2752.sizes C (q - 4))
    (need : I → Prop) (row : Key → Fin 14)
    (i : {i // ReaderLeaf.missing pg a q leaf tag game atom need i}) (k : Key) (w : Answer) : Prop :=
  let c := copies i.val
  k.1 = tag i.val ∧
    ∃ (j : Fin (q - 4)) (y : Query) (es : Uniform2754.Compiler.History images2752.sizes),
      Ask c.source c.tree Desk.labels j.val y es ∧
      frame y = none ∧ y ≠ padding ∧ cached y es = none ∧ ¬ Form y ∧
      k.2 = (c.entries es,y) ∧
      (actionTable2752 (row (tag i.val,k.2))).k ≤ visibleBalance (fun l => row (tag i.val,l))
        (c.entries es) + 1 ∧ (tapeAt c.tape es).toFin = w

theorem ordinary_rowTest_iff
    (hq : 4 ≤ q) (copies : I → Copy images2752.sizes C (q - 4))
    (matched : ∀ i, (copies i).Matches (leaf (tag i)).desk)
    (tree : ∀ i, (leaf (tag i)).physical.tree pg a q = (copies i).tree)
    (tape : ∀ i, Panel.suffix (atom i).2.2 = (copies i).tape)
    (digest : ∀ i, (atom i).2.1 = (copies i).digest)
    (lookup : ∀ i, opening (config (game i)) (atom i).1 (atom i).2.1 = (copies i).lookup)
    (need : I → Prop) (row : Key → Fin 14) (cost : I → ℚ) :
    ReaderLeaf.rowTest pg a q leaf tag game atom need row cost ↔
      ReaderLeaf.smallRows row ∧
        (∀ i, cost i ≤ visibleCopyCost a leaf tag game atom row i) ∧
        Allocation row (ordinaryMarkEdge a leaf tag game atom copies need row) := by
  have edges : ReaderLeaf.markEdge pg a q leaf tag game atom need row =
      ordinaryMarkEdge a leaf tag game atom copies need row := by
    funext i k w
    apply propext
    exact and_congr Iff.rfl
      (ordinary_edge_iff a (leaf (tag i.val)) (game i.val) (atom i.val) (copies i.val)
        (matched i.val) (tree i.val) (tape i.val) (digest i.val) (lookup i.val) hq
        (fun l => row (tag i.val,l)) k.2 w)
  have fees (i : I) :
      ((ReaderLeaf.assigned leaf row (fun _ _ => False) (tag i)).paidTag pg a q).rateSum
          (game i) (atom i) = visibleCopyCost a leaf tag game atom row i :=
    (ReaderLeaf.total_paid pg a q leaf tag game atom row i).trans
      (visible_feeTotal a (leaf (tag i)) (game i) (atom i) (fun l => row (tag i,l)))
  unfold ReaderLeaf.rowTest ReaderLeaf.pays
  rw [edges]
  simp_rw [fees]

def visibleRowLoss (row : Key → Fin 14) (k : Key) : ℚ :=
  floorQ - (actionTable2752 (row k)).fee

theorem visible_copy_loss (row : Key → Fin 14) (i : I) :
    visibleCopyCost a leaf tag game atom (fun _ => 7) i -
        visibleCopyCost a leaf tag game atom row i =
      ∑ j ∈ copyFreeSet a leaf tag game atom i,
        visibleRowLoss row (copyVisibleKey a leaf tag game atom i j) := by
  simp only [visibleCopyCost, visibleRowLoss, row7_fee_eq_floorQ, sum_sub_distrib]
  ring

section Population
variable [Fintype I]

def freeOccurrences : Finset (I × Fin (q - 4)) :=
  (univ.product univ).filter fun z => z.2 ∈ copyFreeSet a leaf tag game atom z.1

theorem weighted_visible_loss (row : Key → Fin 14) (wt : I → ℚ) :
    let occ := freeOccurrences a leaf tag game atom
    let key := fun z : I × Fin (q - 4) => copyVisibleKey a leaf tag game atom z.1 z.2
    (∑ i, wt i * (visibleCopyCost a leaf tag game atom (fun _ => 7) i -
          visibleCopyCost a leaf tag game atom row i)) =
      ∑ k ∈ occ.image key, (∑ z ∈ occ.filter (fun z => key z = k), wt z.1) * visibleRowLoss row k := by
  intro occ key
  have group : (∑ i, ∑ j ∈ copyFreeSet a leaf tag game atom i,
        wt i * visibleRowLoss row (key (i,j))) =
      ∑ z ∈ occ, wt z.1 * visibleRowLoss row (key z) := by
    change _ = ∑ z ∈ freeOccurrences a leaf tag game atom, _
    conv_rhs => rw [freeOccurrences, sum_filter, sum_product]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    have fin : (univ.filter fun j => j ∈ copyFreeSet a leaf tag game atom i) =
        copyFreeSet a leaf tag game atom i := by
      ext j
      simp
    rw [fin]
  calc
    _ = ∑ i, ∑ j ∈ copyFreeSet a leaf tag game atom i,
        wt i * visibleRowLoss row (key (i,j)) := by
      simp_rw [visible_copy_loss, mul_sum] <;> rfl
    _ = ∑ z ∈ occ, wt z.1 * visibleRowLoss row (key z) := group
    _ = ∑ k ∈ occ.image key, ∑ z ∈ occ.filter (fun z => key z = k),
        wt z.1 * visibleRowLoss row (key z) :=
      (sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem key hz) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [sum_mul]
      exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

end Population

#print axioms ordinary_rowTest_iff
#print axioms visible_copy_loss
#print axioms weighted_visible_loss
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
