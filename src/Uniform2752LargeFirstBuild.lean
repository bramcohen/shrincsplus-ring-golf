import Uniform2752LargeFirstEntries

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false

def emptyEntry : Entry := ⟨fun _ _ _ => 0,fun _ _ _ => le_rfl⟩

theorem empty_layer (k : Fin 3) (z : Fin 11) (p e : ℕ) (x : Entry) :
    (buildPiece k z p e x emptyEntry).block = unmarked (x.layer k z p e) := by
  simp [buildPiece,unmarked,Entry.layer,Entry.cut,emptyEntry]

structure Inputs where
  x : Fin 11 → Entry
  y : Fin 11 → Entry
  normal : ℚ
  nonneg : 0 ≤ normal
  guard : Bool → Fin 34 → ℚ

namespace Inputs
variable (A : Inputs) (k : Fin 3) (j p e : ℕ)

def changeAt (z : Fin 11) := if z.val < (j+1)/4 then emptyEntry else A.y z

def pieces : Flow := fun z => buildPiece k z p e (A.x z) (A.changeAt j z)

def levels := List.ofFn fun i => (A.pieces k j p e i).block

theorem length_levels : (A.levels k j p e).length = 11 := by simp [levels]

theorem prefix_levels :
    (((A.levels k j p e).take ((j+1)/4)).map Marked.plain).map unmarked =
      (A.levels k j p e).take ((j+1)/4) := by
  rw [List.map_map]
  refine List.ext_getElem (by simp) ?_
  intro n hn ht
  have h := ht
  rw [List.length_take,A.length_levels] at h
  have lt : n < (j+1)/4 := by omega
  simp only [List.getElem_map,List.getElem_take,levels,List.getElem_ofFn,
    Function.comp_apply,pieces,changeAt,if_pos lt,empty_layer]
  rfl

def makeRow (hj : j < 36) : FirstRow j where
  pre := ((A.levels k j p e).take ((j+1)/4)).map Marked.plain
  head := (A.levels k j p e)[(j+1)/4]'(by rw [A.length_levels];omega)
  tail := (A.levels k j p e).drop ((j+1)/4+1)
  splitAt := by rw [List.length_map,List.length_take,A.length_levels];omega
  blocks := by rw [List.length_map,List.length_take,List.length_drop,A.length_levels];omega
  normal := A.normal
  normal_nonneg := A.nonneg
  guard := A.guard

theorem packed (hj : j < 36) :
    let r := A.makeRow k j p e hj
    A.levels k j p e = pack r.pre r.head r.tail := by
  simp only [makeRow,pack,A.prefix_levels]
  rw [← List.drop_eq_getElem_cons (by rw [A.length_levels];omega),List.take_append_drop]

end Inputs

theorem built_contact {k : Fin 3} {q e j : ℕ} (P : Plan q) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (fourth k q)) (hj : j < 36) (A : Inputs)
    (contact : ∀ t, admissible k q e t →
      fixedValue P k e j b t ≤ pathBill k q (A.pieces k j (past (fourth k q) e) e) true
        (fun i => A.guard (decide (4 ≤ i.2.val)) i.1) A.normal t) :
    FirstCover.value P k e j b ≤ (A.makeRow k j (past (fourth k q) e) e hj).cost k q e := by
  let p := past (fourth k q) e
  exact fixed_contact P b he _ (A.pieces k j p e) (A.packed k j p e hj)
    (built_filters k p e A.x (A.changeAt j) true)
    (built_filters k p e A.x (A.changeAt j) false) contact

#print axioms built_contact
#print axioms Inputs.packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
