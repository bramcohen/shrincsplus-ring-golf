import Uniform2752InteriorBandBlockRead

/-! A flag occurring once in a block reads its own output in
the plain row and in every change row it supplies. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false

theorem atChange_lookup (d f : ℕ) (xs : QFlags) (v : QVec)
    (found : qlookup xs d = some v) (tail : QFlags) :
    qlookup (atChange d f xs ++ tail) f = some v := by
  induction xs with
  | nil => simp [qlookup] at found
  | cons p xs ih =>
    by_cases eq : p.1 = d
    · simp [qlookup,eq] at found
      simp [atChange,qlookup,eq,found]
    have rest : qlookup xs d = some v := by
      simpa [qlookup,List.find?_cons,eq] using found
    simpa [atChange,Ne.symm eq] using ih rest

theorem other_flag (d f g : ℕ) (ne : g ≠ f) (xs tail : QFlags) :
    qlookup (atChange d g xs ++ tail) f = qlookup tail f := by
  induction xs with
  | nil => simp [atChange]
  | cons p xs ih =>
    by_cases eq : d = p.1
    · simpa [qlookup,atChange,List.find?_cons,ne,eq] using ih
    simpa [atChange,eq] using ih

theorem lookup_flags (fs : List FlagIn) (nd : (fs.map FlagIn.f).Nodup)
    (r : FlagStepFn) (fi : FlagIn) (mem : fi ∈ fs) :
    qlookup (fs.map fun a => (a.f,(r a).1)) fi.f = some (r fi).1 ∧
    ∀ d v, qlookup (r fi).2 d = some v →
      qlookup (fs.flatMap fun a => atChange d a.f (r a).2) fi.f = some v := by
  induction fs with
  | nil => simp at mem
  | cons a fs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl|mem
    · refine ⟨by simp [qlookup],fun d v h => ?_⟩
      rw [List.flatMap_cons]
      exact atChange_lookup _ _ _ _ h _
    have ne : a.f ≠ fi.f := fun eq => nd.1 (List.mem_map.mpr ⟨fi,mem,eq.symm⟩)
    obtain ⟨plain,change⟩ := ih nd.2 mem
    refine ⟨?_,fun d v h => ?_⟩
    · simpa [qlookup,List.find?_cons,ne] using plain
    rw [List.flatMap_cons,other_flag _ _ _ ne]
    exact change d v h

#print axioms lookup_flags
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
