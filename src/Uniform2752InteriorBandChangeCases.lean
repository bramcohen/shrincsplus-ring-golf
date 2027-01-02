import Uniform2752InteriorBandTargets
import Uniform2752InteriorBandFlag

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false


section
def carried (Z : QChanges) (d : ℕ) :=
  ((Z.find? (fun p => p.1 == d)).map Prod.snd).getD []

private theorem carry_map (Z : QChanges) (d e f : ℕ) (v : QVec)
    (found : e = d → (Z.find? (fun p => p.1 == d)).isSome) :
    carried (Z.map fun p => if p.1 == d then (p.1,p.2 ++ [(f,v)]) else p) e =
      carried Z e ++ (if e = d then [(f,v)] else []) := by
  induction Z with
  | nil =>
    have ne : e ≠ d := by simpa using found
    simp [carried,ne]
  | cons p Z ih =>
    by_cases he : p.1 = e
    · subst e
      by_cases hd : p.1 = d <;> simp [carried,hd]
    have h : e = d → (Z.find? (fun p => p.1 == d)).isSome := by
      intro eq
      subst d
      simpa [List.find?_cons,he] using found rfl
    by_cases hd : p.1 = d
    · subst d
      simpa [carried,List.find?_cons,he] using ih h
    simpa [carried,List.find?_cons,he,hd] using ih h

theorem carried_add (Z : QChanges) (d e f : ℕ) (v : QVec) :
    carried (qaddChange Z d f v) e = carried Z e ++ (if e = d then [(f,v)] else []) := by
  rw [qaddChange]
  split
  · rename_i h
    exact carry_map Z d e f v (by simp [h])
  rename_i h
  by_cases eq : e = d
  · subst e
    simp [carried,List.find?_append,h]
  simp [carried,List.find?_append,eq,Ne.symm eq]
end

section
def atChange (e f : ℕ) (xs : List (ℕ × QVec)) : QFlags :=
  xs.flatMap fun p => if e = p.1 then [(f,p.2)] else []

theorem carried_fold (Z : QChanges) (e f : ℕ) (xs : List (ℕ × QVec)) :
    carried (xs.foldl (fun z p => qaddChange z p.1 f p.2) Z) e =
      carried Z e ++ atChange e f xs := by
  induction xs generalizing Z with
  | nil => simp [atChange]
  | cons p xs ih =>
    rw [List.foldl_cons,ih,carried_add,List.append_assoc]
    rfl

abbrev FlagStepFn := FlagIn → QVec × List (ℕ × QVec)

def appendFlag (r : FlagStepFn) (st : QFlags × QChanges) (fi : FlagIn) : QFlags × QChanges :=
  (st.1 ++ [(fi.f,(r fi).1)],
    (r fi).2.foldl (fun z p => qaddChange z p.1 fi.f p.2) st.2)

theorem plain_fold (r : FlagStepFn) (st : QFlags × QChanges) (fs : List FlagIn) :
    (fs.foldl (appendFlag r) st).1 =
      st.1 ++ fs.map (fun fi => (fi.f,(r fi).1)) := by
  induction fs generalizing st with
  | nil => simp
  | cons fi fs ih => rw [List.foldl_cons,ih,appendFlag]; simp

theorem change_fold (r : FlagStepFn) (st : QFlags × QChanges) (fs : List FlagIn) (e : ℕ) :
    carried (fs.foldl (appendFlag r) st).2 e =
      carried st.2 e ++ fs.flatMap (fun fi => atChange e fi.f (r fi).2) := by
  induction fs generalizing st with
  | nil => simp
  | cons fi fs ih =>
    rw [List.foldl_cons,ih,appendFlag]
    simp only [carried_fold,List.flatMap_cons,List.append_assoc]

variable (den front : ℕ) (st : QFlags × QChanges) (B : BlockIn)

def flagResult := qflagStep den front st.1 st.2 B.first

theorem plain_block :
    (qblockStep den front st B).1 =
      B.flags.map (fun fi => (fi.f,(flagResult den front st B fi).1)) :=
  plain_fold (flagResult den front st B) ([],[]) B.flags

theorem change_block (e : ℕ) :
    carried (qblockStep den front st B).2 e =
      B.flags.flatMap (fun fi => atChange e fi.f (flagResult den front st B fi).2) :=
  change_fold (flagResult den front st B) ([],[]) B.flags e
end

section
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
end

section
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
end

theorem carried_mem {Z : QChanges} {d : ℕ} (present : carried Z d ≠ []) :
    (d,carried Z d) ∈ Z := by
  unfold carried at *
  cases h : Z.find? (fun p => p.1 == d) with
  | none => simp [h] at present
  | some p =>
    have found := List.find?_some h
    have eq : p.1 = d := beq_iff_eq.mp found
    have mem := List.mem_of_find?_eq_some h
    exact (show (d,p.2) ∈ Z by rw [← eq]; exact mem)

inductive ChangeSource (V : QFlags) (Z : QChanges) (fi : FlagIn) : ℕ → Op → QFlags → Prop
  | plain : ChangeSource V Z fi 0 fi.plain V
  | old {d W} : (d,W) ∈ Z → ChangeSource V Z fi d fi.plain W
  | localOp {d op} : (d,op) ∈ fi.locals → ChangeSource V Z fi d op V

theorem ChangeSource.entry {V : QFlags} {Z : QChanges} {fi : FlagIn} {d : ℕ} {op : Op} {W : QFlags}
    (src : ChangeSource V Z fi d op W) :
    (d,qadvance op W fi.f) ∈ changes V Z fi := by
  cases src with
  | plain => exact List.mem_cons_self
  | old h => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩))
  | localOp h => exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩))

theorem source_of_change {V : QFlags} {Z : QChanges} {fi : FlagIn} {d : ℕ} {v : QVec}
    (mem : (d,v) ∈ changes V Z fi) :
    ∃ op W, ChangeSource V Z fi d op W ∧ v = qadvance op W fi.f := by
  rw [changes,List.mem_cons,List.mem_append] at mem
  rcases mem with e|a|b
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨_,_,.plain,rfl⟩
  · obtain ⟨⟨u,W⟩,h,e⟩ := List.mem_map.mp a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨_,_,.old h,rfl⟩
  obtain ⟨⟨u,op⟩,h,e⟩ := List.mem_map.mp b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨_,_,.localOp h,rfl⟩

end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
