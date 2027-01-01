import Uniform2752InteriorJointMode

/-! JointDispatch2752. Use a single family of scalar rows indexed by code. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
noncomputable section
variable {k : Fin 3} {q : ℕ}

def Dispatch (S : Source k q) (c : Case) (a : Dated.Data) (m : ℕ → Dated.Menu)
    (phys : PhysicalRow) (g : Program State) (b : ℕ) (s : State) : Prop :=
  let A := Dated.fill q c a m
  let p := Dated.inputs k q c A
  let n := s.2.2.1.val
  let d := (addr b s).change
  (∀ y, g.w b s y = 0) ∨
    ∀ fi ∈ (Dated.matrixBlock c A b).flags, (addr b s).flag = fi.f →
      if b = c.2.2/4 then
        ∃ v : ℕ → State → ℚ,
          (∀ e ∈ (alternatives p b fi).map Prod.fst, RowCost S c phys b s e (v e) ∧
            ∀ y, v e y ≠ 0 → (addr (b+1) y).change = nextCode c.2.2 b e) ∧
          ∀ y, g.w b s y ≤ scale b n * mixture (alternatives p b fi)
            (Dated.sieveRate q (m fi.f) n) (fun dv => v dv.1) y
      else
        d ∈ (alternatives p b fi).map Prod.fst ∧
          ∃ v : State → ℚ, RowCost S c phys b s d v ∧ ∀ y, g.w b s y ≤ scale b n * v y

theorem dispatchDate (S : Source k q) (c : Case) (a : Dated.Data) (m : ℕ → Dated.Menu)
    (phys : PhysicalRow) (g : Program State) (b : ℕ) (s x : State)
    (hb : b < 11) (live : EdgeLive (supported S.family c) b s x)
    (shape : (a.flags b).map Dated.Flag.f = labels b) (marks : g.mark b s = mark b s)
    (h : Dispatch S c a m phys g b s) :
    PhysicalDate phys (Dated.quote (Dated.tariff q m (c.2.2/4)))
      (Dated.inputs k q c (Dated.fill q c a m)) g addr b s := by
  rcases h with dead|active
  · exact .inactive dead
  have key := (edgeFlags S c b s x live).1
  rw [← shape,← Dated.filledLabels q c a m b] at key
  obtain ⟨fi,hf,label⟩ := List.mem_map.mp key
  have test := active fi hf label.symm
  by_cases first : b = c.2.2/4
  · rw [if_pos first] at test
    obtain ⟨v,rows,up⟩ := test
    have atS : addr b s = ⟨0,fi.f,s.2.2.1.val⟩ := by
      rw [label,← firstCode S c b s x live first]
      simp [addr,show b ≠ 11 by omega]
    have nd : ((a.flags b).map Dated.Flag.f).Nodup := by rw [shape]; exact labelsNodup b
    have n := (edgeCounts S c b s x live).1
    rw [← first]
    refine Dated.sieveFirst k q c a m b _ first hb phys g addr s fi (fun dv => v dv.1)
      atS n nd hf ?_ up
    intro e op W src
    have mem : e ∈ (alternatives (Dated.inputs k q c (Dated.fill q c a m)) b fi).map Prod.fst :=
      List.mem_map.mpr ⟨_,src.entry,rfl⟩
    obtain ⟨row,dest⟩ := rows e mem
    rw [marks]
    exact modeStep hb fi hf label.symm src row dest
  · rw [if_neg first] at test
    obtain ⟨hit,v,row,up⟩ := test
    obtain ⟨⟨d,z⟩,mem,eq⟩ := List.mem_map.mp hit
    change d = (addr b s).change at eq
    subst d
    obtain ⟨op,W,src,_⟩ := source_of_change mem
    refine ordinaryDate marks hb first ?_ fi hf label.symm src row up
    rw [Dated.filledLabels,shape]
    exact labelsNodup b

#print axioms dispatchDate
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
