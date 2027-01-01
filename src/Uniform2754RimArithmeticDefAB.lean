import Uniform2754RimArithmeticDefFast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedAB
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

abbrev CenterAtom := ℕ × ℕ × ℕ

def computeAB (bits : List Bool) : List CenterAtom :=
  let p : Pattern := bits.map (fun s => (s,false,false))
  words.map fun z => (exitMask 0 p z.1 initial, countMask 0 p z.1 initial, z.2)

def abLookup : List Bool → List CenterAtom := computeAB

theorem abLookup_compute (bits : List Bool) : abLookup bits = computeAB bits := rfl

theorem abLookup_eq (bits : List Bool) :
    abLookup bits = words.map fun z =>
      (a (bits.map fun s => (s,false,false)) z.1,
       b (bits.map fun s => (s,false,false)) z.1,z.2) := by
  rw [abLookup_compute]
  simp only [computeAB,exitMask_eq,countMask_eq,a,b]

def abRanks (p : Pattern) : List CenterAtom := abLookup (p.map Prod.fst)

theorem center_projection (p : Pattern) (t : Word) :
    a (p.map fun s => (s.1,false,false)) t = a p t ∧
    b (p.map fun s => (s.1,false,false)) t = b p t := by
  have e (i : ℕ) (v : Word) :
      depart i (p.map fun s => (s.1,false,false)) t v = depart i p t v ∧
      clears i (p.map fun s => (s.1,false,false)) t v = clears i p t v := by
    induction p generalizing i with
    | nil => exact ⟨rfl,rfl⟩
    | cons s p ih => simp only [List.map_cons,depart,clears,List.length_map,
        (ih (i+1)).1,(ih (i+1)).2,and_self]
  simp only [a,b,exits,lose,(e 0 _).1,(e 0 _).2,and_self]

theorem abRanks_eq (p : Pattern) :
    abRanks p = words.map fun z => (a p z.1, b p z.1, z.2) := by
  rw [abRanks,abLookup_eq]
  simp only [List.map_map,Function.comp_def,(center_projection p _).1,(center_projection p _).2]

#print axioms abLookup_compute
#print axioms abLookup_eq
#print axioms center_projection
#print axioms abRanks_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedAB
