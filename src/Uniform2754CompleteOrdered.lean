import Uniform2754ChainRepairPhysicalAlias
import Uniform2754CompleteSizes
import Uniform2754ChainRepairPhysicalReduction
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
open Return.OrbitBill
variable {g : List Tile} {j : ℕ} {y : Ticket}

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Sizes

/-- Use the witness assigned by the residual partition itself. This avoids
assuming equality of two independently chosen complete covers. -/
theorem orderedShape (hj : Ordinary2754.interior j) (m : Fin 9) (short : m.val < 8) :
    occurrenceCost (Ordinary2754.shape j (m.val+3)) k n ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ filtered k n j m, drawPrice k n j g y) := by
  have hi : j < 44 := lt_of_le_of_lt hj.2 (by decide)
  refine casesCost k n _ (fun _ => filtered k n j m)
    (fun y g b => ∃ f : Fin g.length ↪ Fin n, fixedRole k y j g f b)
    (fun y g => drawPrice k n j g y) ?_ ?_
  · intro y b e
    obtain ⟨e,xs,p,len⟩ := e
    have hspan : span j = 11 := by unfold span; have u := hj.2; omega
    have w : realization k y j (span j) b xs := by rw [hspan]; exact p
    have key := Cover.enumerated w (span_le j)
    have both : HighSource.sides k y j b :=
      ⟨e.1.2, fun t _ l => e.1.1.1 t l, e.1.1.2⟩
    refine ⟨_,mem_filter.mpr ⟨?_,fitRoute w (span_le j),?_⟩,?_⟩
    · rw [choices,if_pos short,←len]
      exact List.mem_toFinset.mpr key
    · intro z hz
      obtain ⟨a,h,rfl⟩ := List.mem_map.mp hz
      exact noEarly b _ _ (y:=y) (k:=k) (j:=j) (Cover.Band.Trail.after _ w _ h).1.2
    exact injectRoles k y j (span_le j) b both _ w (by omega)
  intro y g hg
  exact (roleCeiling k y j hi g).trans_eq (drawEq (mem_filter.mp hg).2.1 hi)

/-- Use the witness assigned by the residual partition itself. This avoids
assuming equality of two independently chosen complete covers. -/
theorem orderedGroup (hj : Ordinary2754.interior j) (m : Fin 8) (hm : m.val < 7) :
    occurrenceCost (Ordinary2754.Triple.Repair.Lag.Physical.Sizes.group j m) k n ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ filtered k n j m.succ, drawPrice k n j g y) := by
  refine (Ordinary2754.Triple.Repair.Lag.Physical.Sizes.bounded hj hm).trans ?_
  exact orderedShape hj m.succ (by rw [Fin.val_succ]; omega)

theorem orderedTriple (hj : Ordinary2754.interior j) :
    occurrenceCost (Ordinary2754.shape j 3) k n ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ filtered k n j 0, drawPrice k n j g y) :=
  orderedShape hj 0 (by decide)

#print axioms orderedTriple
/-- The large class can use repeated labels, with at most two added
positions. Its price uses the alias partition instead of injections. -/
theorem aliasesGroup (hj : Ordinary2754.interior j) (hi : j<44) (m : Fin 8) (hm : m.val = 7) :
    occurrenceCost (Ordinary2754.Triple.Repair.Lag.Physical.Sizes.group j m) k n ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ lastNames (span j) n,nameFee k n j hi y g) := by
  refine casesCost k n _ (fun _ => lastNames (span j) n)
    (named k n j) (nameFee k n j hi) ?_ (fun y g _ => nameBound k n j hi y g)
  intro y b e
  obtain ⟨l,⟨e,xs,p,len⟩,_,_,eq⟩ :=
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Sizes.selected hj e
  have hspan : span j = 11 := by unfold span; have u := hj.2; omega
  have w : realization k y j (span j) b xs := by rw [hspan]; exact p
  have both : HighSource.sides k y j b := ⟨e.1.2,fun t _ l => e.1.1.1 t l,e.1.1.2⟩
  have lower : 11 ≤ xs.length := by omega
  refine ⟨_,?_,extract (span_le j) both w⟩
  exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨lower,atMostLoad w (span_le j)⟩,
    List.mem_toFinset.mpr (Cover.enumerated w (span_le j))⟩

def residualFee (k : Fin 3) (n j : ℕ) (hi : j<44) (m : Fin 8) :=
  if m.val < 7 then
    Load.unitCap k * avg (fun y => ∑ g ∈ filtered k n j m.succ,drawPrice k n j g y)
  else
    Load.unitCap k * avg (fun y => ∑ g ∈ lastNames (span j) n,nameFee k n j hi y g)

theorem residualBound (hj : Ordinary2754.interior j) (hi : j<44) (m : Fin 8) :
    occurrenceCost (Ordinary2754.Triple.Repair.Lag.Physical.Sizes.group j m) k n ≤ residualFee k n j hi m := by
  unfold residualFee
  split
  · next h => exact orderedGroup hj m h
  · exact aliasesGroup hj hi m (by omega)

#print axioms residualBound
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
