import Uniform2754ChainRepairPhysicalCodes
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
variable {j : ℕ}

def aliases (g : List Tile) := univ.filter (coding g)

def named (k : Fin 3) (n j : ℕ) (y : Ticket) (g : List Tile) (b : Bucket n) :=
  ∃ r∈aliases g, ∃ v,constrained k y j g r v b

def nameFee (k : Fin 3) (n j : ℕ) (hi : j<44) (y : Ticket) (g : List Tile) :=
  ∑ r∈aliases g,codeFee k y j g r n hi

theorem nameBound (k : Fin 3) (n j : ℕ) (hi : j<44) (y : Ticket) (g : List Tile) :
    probability (named k n j y g) ≤ nameFee k n j hi y g :=
  bucketUnion _ (aliases g)
    (fun r b => ∃ v,constrained k y j g r v b)
    (fun r => codeFee k y j g r n hi)
    (fun _ a => a) (fun r _ => fixedFee k y j g r n hi)

theorem extract {h : ℕ} (hh : h ≤ 11) {y : Ticket} {b : Bucket n}
    (both : HighSource.sides k y j b) {xs : List (Cover.Mark (Fin n))}
    (w : realization k y j h b xs) :
    named k n j y (xs.map Cover.forget) b := by
  obtain ⟨r,v,u,l⟩ := headsCoding w hh
  refine ⟨r,mem_filter.mpr ⟨mem_univ _,u⟩,v,both,?_⟩
  intro i
  rw [l i]
  let c : Fin (xs.map Cover.forget).length ≃ Fin xs.length := finCongr (List.length_map _)
  have eq : (xs.map Cover.forget).get i = Cover.forget (xs.get (c i)) := by
    simp [List.get_eq_getElem,c]
  rw [eq]
  exact (Cover.Band.Trail.after _ w _ (List.get_mem xs (c i))).1.2.2.2

def lastNames (h n : ℕ) := (Icc 11 (n+2)).biUnion (templates h)

theorem restCost (hi : j<44) :
    piece k n j 8 ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ lastNames (span j) n,nameFee k n j hi y g) := by
  refine casesCost k n _ (fun _ => lastNames (span j) n)
    (named k n j) (nameFee k n j hi) ?_ (fun y g _ => nameBound k n j hi y g)
  intro y b e
  have len := (counted k n j _ (span_le j) y b _ e).2.2 (by decide)
  rw [selected,dif_pos e.1] at len
  obtain ⟨w,_,_⟩ := (physicalShapes k n j _ y b e.1 (span_le j)).choose_spec
  refine ⟨_,?_,extract (span_le j) ⟨e.1.1.2,fun t _ l => e.1.1.1.1 t l,e.1.1.1.2⟩ w⟩
  exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨len,atMostLoad w (span_le j)⟩,
    List.mem_toFinset.mpr (Cover.enumerated w (span_le j))⟩

#print axioms restCost
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

