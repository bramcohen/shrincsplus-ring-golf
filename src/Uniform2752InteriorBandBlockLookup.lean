import Uniform2752InteriorBandFlagLookup
import Uniform2752InteriorBandFlag

/-! An ordinary block advances either an existing change
through its plain operator, or a new local change through its
own operator. The two sources share a single index space. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false

theorem lookup_unique (xs : QFlags) (nd : (xs.map Prod.fst).Nodup)
    {d : ℕ} {v : QVec} (mem : (d,v) ∈ xs) : qlookup xs d = some v := by
  induction xs with
  | nil => simp at mem
  | cons p xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl|mem
    · simp [qlookup]
    have ne : p.1 ≠ d := fun e => nd.1 (e.symm ▸ List.mem_map_of_mem mem)
    simpa [qlookup,List.find?_cons,ne] using ih nd.2 mem

variable (den front : ℕ) (st : QFlags × QChanges) (B : BlockIn)

theorem read_plain (nd : (B.flags.map FlagIn.f).Nodup) {fi : FlagIn} (mem : fi ∈ B.flags) :
    qlookup (qblockStep den front st B).1 fi.f = some (flagResult den front st B fi).1 := by
  rw [plain_block]
  exact (lookup_flags _ nd _ fi mem).1

theorem read_change (nd : (B.flags.map FlagIn.f).Nodup) {fi : FlagIn} (mem : fi ∈ B.flags)
    (ordinary : B.first = false) (unique : (changes st.1 st.2 fi |>.map Prod.fst).Nodup)
    {d : ℕ} {v : QVec} (entry : (d,v) ∈ changes st.1 st.2 fi) (nz : d ≠ 0) :
    qlookup (carried (qblockStep den front st B).2 d) fi.f = some (qscale den v) := by
  rw [change_block]
  apply (lookup_flags _ nd _ fi mem).2
  unfold flagResult
  rw [ordinary]
  simp only [qflagStep,Bool.false_eq_true,if_false]
  rw [changes,List.map_cons,List.nodup_cons] at unique
  rw [changes,List.mem_cons] at entry
  refine lookup_unique _ ?_ (List.mem_map.mpr ⟨(d,v),entry.resolve_left
    (fun e => nz (congrArg Prod.fst e)),rfl⟩)
  rw [List.map_map]
  exact unique.2

#print axioms read_plain
#print axioms read_change
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
