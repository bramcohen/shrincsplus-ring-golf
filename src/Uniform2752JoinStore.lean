import Uniform2752JoinClean

/-! Physical slot indices are local to one producer. The old-pair search
sees only A, while twin comparisons see every allocation. -/

namespace Uniform2752.JoinStore
open Uniform2752.JoinPackets Uniform2752.JoinProducer Uniform2752.JoinReplay
open Uniform2752.JoinClean Uniform2752.JoinHeap
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

variable {X V : Type} [DecidableEq X]

def cells (A U : List X) := A ++ U.filter (fun x => decide (x ∉ A))

def refs (A U : List X) := U.map (fun x => (cells A U).idxOf x)

variable {A U B : List X} {x : X} {read : X → V}

theorem mem_cells : x ∈ cells A U ↔ x ∈ A ++ U := by
  by_cases h : x ∈ A <;> simp [cells,h]

theorem distinct (ha : A.Nodup) (hu : U.Nodup) : (cells A U).Nodup := by
  refine List.nodup_append.mpr ⟨ha,hu.filter _,?_⟩
  intro a h b hb e
  subst b
  exact of_decide_eq_true (List.mem_filter.mp hb).2 h

theorem vector (A U : List X) (hu : U.Nodup) : (refs A U).Nodup := by
  refine List.Nodup.map_on ?_ hu
  intro a h b _ e
  exact (List.idxOf_inj (mem_cells.mpr (List.mem_append_right A h))).mp e

/-- The address returned by searching A, allocating at END on a miss. -/
def nextRef (A U : List X) (x : X) :=
  if x ∈ A then A.idxOf x else (cells A U).length

theorem insert (fresh : x ∉ U) :
    cells A (U ++ [x]) = (if x ∈ A then cells A U else cells A U ++ [x]) ∧
    refs A (U ++ [x]) = refs A U ++ [nextRef A U x] := by
  have step : cells A (U ++ [x]) = cells A U ++ (if x ∈ A then [] else [x]) := by
    by_cases h : x ∈ A <;> simp [cells,List.filter_append,h]
  constructor
  · rw [step]
    split <;> simp
  unfold refs
  rw [step,List.map_append,List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro a ha
    exact List.idxOf_append_of_mem (mem_cells.mpr (List.mem_append_right A ha))
  · unfold nextRef
    split
    · rename_i h
      rw [List.append_nil]
      unfold cells
      rw [List.idxOf_append_of_mem h]
    · rename_i h
      have m : x ∉ cells A U := by simp [mem_cells,h,fresh]
      rw [List.idxOf_append_of_notMem m]
      simp

structure Safe (read : X → V) (A B : List X) : Prop where
  clear : ∀ a ∈ A ++ B, ∀ b ∈ A ++ B, read a = read b → a = b
  first : (A.map read).Nodup
  batch : (B.map read).Nodup

theorem Safe.prefix (h : Safe read A B) (u : U <+: B) :
    ((cells A U).map read).Nodup ∧ (refs A U).Nodup := by
  have hu := (List.Nodup.of_map read h.batch).sublist u.sublist
  have sub : cells A U ⊆ A ++ B := by
    intro a ha
    rcases List.mem_append.mp (mem_cells.mp ha) with m | m
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ (u.subset m)
  exact ⟨List.Nodup.map_on (fun a ha b hb => h.clear a (sub ha) b (sub hb))
    (distinct (List.Nodup.of_map read h.first) hu), vector A U hu⟩

theorem Safe.step (h : Safe read A B) (u : U ++ [x] <+: B) :
    refs A (U ++ [x]) = refs A U ++ [nextRef A U x] ∧
    (x ∈ A ∧ cells A (U ++ [x]) = cells A U ∨
     x ∉ A ∧ cells A (U ++ [x]) = cells A U ++ [x] ∧
       read x ∉ (cells A U).map read) := by
  have hu := (List.Nodup.of_map read h.batch).sublist u.sublist
  have m : x ∉ U := fun hx => (List.nodup_append.mp hu).2.2 x hx x (by simp) rfl
  obtain ⟨e,r⟩ := insert (A := A) m
  refine ⟨r,?_⟩
  split at e
  · exact Or.inl ⟨by assumption,e⟩
  · refine Or.inr ⟨by assumption,e,?_⟩
    have nd := (h.prefix u).1
    rw [e,List.map_append,List.map_singleton] at nd
    exact fun hx => (List.nodup_append.mp nd).2.2 _ hx _ (by simp) rfl

variable [Inhabited V]

def load (read : X → V) (A B : List X) (i : ℕ) :=
  ((cells A B)[i]?.map read).getD default

theorem contents (read : X → V) (A B : List X) :
    (refs A B).map (load read A B) = B.map read := by
  rw [refs,List.map_map]
  apply List.map_congr_left
  intro a ha
  have h : (cells A B).idxOf a < (cells A B).length :=
    List.idxOf_lt_length_iff.mpr (mem_cells.mpr (List.mem_append_right A ha))
  simp only [Function.comp_apply,load,List.getElem?_eq_getElem h,List.getElem_idxOf h]
  rfl

omit [Inhabited V] in
theorem first_ref (A B : List X) (ha : A.Nodup) (i : ℕ) (hi : i < A.length) :
    (cells A B).idxOf A[i] = i := by
  unfold cells
  rw [List.idxOf_append_of_mem (List.getElem_mem hi),ha.idxOf_getElem i hi]

omit [Inhabited V] in
theorem Safe.old (h : Safe read A B) {a b : X} (ha : a ∈ A ++ B) (hb : b ∈ A ++ B) :
    read a = read b ↔ (cells A B).idxOf a = (cells A B).idxOf b := by
  rw [List.idxOf_inj (mem_cells.mpr ha)]
  exact ⟨h.clear a ha b hb,congrArg read⟩

/-- The two physical pointer comparisons use independent per-child bases. -/
theorem reuse {Y : Type} [DecidableEq Y] {C D : List Y}
    {left : X → Value} {right : Y → Value}
    (hl : Safe left A B) (hr : Safe right C D)
    {a b : X} {c d : Y} (ha : a ∈ A ++ B) (hb : b ∈ A ++ B)
    (hc : c ∈ C ++ D) (hd : d ∈ C ++ D) :
    pack (left a) (right c) = pack (left b) (right d) ↔
      (cells A B).idxOf a = (cells A B).idxOf b ∧
      (cells C D).idxOf c = (cells C D).idxOf d := by
  rw [← hl.old ha hb, ← hr.old hc hd]
  exact ⟨pack_inj _ _ _ _,fun e => congrArg₂ pack e.1 e.2⟩

open Uniform2752.JoinAll Uniform2752.JoinRows Uniform2752.Trees

theorem of_scan {T : Tree} {f : Tree.Prepare} {g : G} {j : ℕ} {s : Shape}
    (c : Clear T f g j s) (u : Unique T f g j s) :
    let r := (scan T f).run g j s
    Safe ((scan T f).read g j) r.first r.batch := ⟨c,u.1,u.2⟩

#print axioms Safe.prefix
#print axioms Safe.step
#print axioms contents
#print axioms reuse
#print axioms of_scan
end
end Uniform2752.JoinStore
