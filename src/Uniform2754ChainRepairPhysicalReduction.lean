import Uniform2754ChainRepairPhysicalPass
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

def drawPrice (k : Fin 3) (n j : ℕ) (g : List Tile) (y : Ticket) :=
  if h : g.length ≤ n then
    (n.descFactorial g.length:ℚ) * avg (fun X =>
      probability (continueCost k y j g h X))
  else 0

theorem drawEq (legal : fits g) (hi : j < 44) :
    roleQuote k y j n hi g = drawPrice k n j g y := by
  unfold roleQuote drawPrice
  by_cases h : g.length ≤ n
  · rw [dif_pos h,dif_pos h,←(roleRule k y j g hi (Fin.castLEEmb h)).pass.total,double h]
    apply congrArg ((n.descFactorial g.length:ℚ) * ·)
    apply congrArg avg
    funext X
    apply congrArg probability
    funext Y
    exact propext (spliceDecomp h legal)
  rw [dif_neg h,dif_neg h]

def filtered (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  (choices (span j) n m).filter (fun g => fits g ∧
    ∀ z ∈ g,Return.floor k j ≤ z.1)

theorem filteredPrice (hi : j<44) (m : Fin 9) (small : m.val<8 ∨ 35≤j) :
    piece k n j m ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ filtered k n j m, drawPrice k n j g y) := by
  refine casesCost k n _ (fun _ => filtered k n j m)
    (fun y g b => ∃ f : Fin g.length ↪ Fin n, fixedRole k y j g f b)
    (fun y g => drawPrice k n j g y) ?_ ?_
  · intro y b e
    have count := (counted k n j _ (span_le j) y b m e).2
    rw [selected,dif_pos e.1] at count
    obtain ⟨w,_,_⟩ := (physicalShapes k n j _ y b e.1 (span_le j)).choose_spec
    have key := Cover.enumerated w (span_le j)
    have both : HighSource.sides k y j b :=
      ⟨e.1.1.2,fun t _ l => e.1.1.1.1 t l,e.1.1.1.2⟩
    refine ⟨_,mem_filter.mpr ⟨?_,fitRoute w (span_le j),?_⟩,?_⟩
    · rw [choices]
      split
      next h =>
        rw [←count.1 h]
        exact List.mem_toFinset.mpr key
      next h =>
        obtain ⟨f,hf⟩ := exactRoles y b both _ w (by unfold span;omega)
        have bound := Fintype.card_le_of_embedding f
        simp only [Fintype.card_fin,List.length_map] at bound
        exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨count.2 (by omega),bound⟩,List.mem_toFinset.mpr key⟩
    · intro z hz
      obtain ⟨a,h,rfl⟩ := List.mem_map.mp hz
      exact noEarly b _ _ (y:=y) (k:=k) (j:=j) (Cover.Band.Trail.after _ w _ h).1.2
    rcases small with h|h
    · exact injectRoles k y j (span_le j) b both _ w (by have l:=count.1 h;omega)
    exact exactRoles y b both _ w (by unfold span;omega)
  intro y g hg
  exact (roleCeiling k y j hi g).trans_eq (drawEq (mem_filter.mp hg).2.1 hi)
#print axioms filteredPrice
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

