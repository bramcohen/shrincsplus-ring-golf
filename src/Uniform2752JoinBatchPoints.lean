import Uniform2752JoinBatchOrder

/-! Output pointers for a partially evaluated nested loop. Each matching
pair contributes one pointer. Only a first-pass miss appends a record.
Refresh may reread all TWINs but it preserves earlier pointer addresses. -/

namespace Uniform2752.JoinBatch
open Uniform2752.JoinStore
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {V X W : Type} [Inhabited V] [DecidableEq X]

def addresses (a : Nat) (A U : List X) :=
  (refs A U).map (fun k => a+32*k)

def Points (a : Nat) (A U : List X) (xs : List (Nat × Nat)) :=
  xs.map Prod.fst = addresses a A U

variable {L R : List V} {agree : V → V → Bool} {pack : V → V → X}
  {i j cap a : Nat} {A U B : List X} {read : X → W} {x : X} {xs ys : List (Nat × Nat)}

theorem Points.length (h : Points a A U xs) : xs.length = U.length := by
  simpa [addresses,refs] using congrArg List.length h

theorem Points.next (h : Points a A U xs) (safe : Safe read A B)
    (pre : U ++ [x] <+: B) (output : ys.map Prod.fst = xs.map Prod.fst ++ [a+32*nextRef A U x]) :
    Points a A (U ++ [x]) ys := by
  unfold Points
  rw [output,h,addresses,addresses,(safe.step pre).1,List.map_append,List.map_singleton]

theorem Points.reuse (h : Points a A U xs) (safe : Safe read A B)
    (pre : U ++ [x] <+: B) {k : Nat} (lt : k < A.length) (hit : A[k] = x)
    (output : ys.map Prod.fst = xs.map Prod.fst ++ [a+32*k]) :
    Points a A (U ++ [x]) ys ∧ cells A (U ++ [x]) = cells A U := by
  have m : x ∈ A := hit ▸ List.getElem_mem lt
  have slot : nextRef A U x = k := by
    rw [nextRef,if_pos m,← hit,(List.Nodup.of_map read safe.first).idxOf_getElem k lt]
  exact ⟨h.next safe pre (by rw [slot]; exact output),
    ((safe.step pre).2.resolve_right (fun no => no.1 m)).2⟩

theorem Points.insert (h : Points a A U xs) (safe : Safe read A B)
    (pre : U ++ [x] <+: B) (miss : x ∉ A)
    (output : ys.map Prod.fst = xs.map Prod.fst ++ [a+32*(cells A U).length]) :
    Points a A (U ++ [x]) ys ∧ cells A (U ++ [x]) = cells A U ++ [x] ∧
      ((cells A U ++ [x]).map read).Nodup := by
  have e := ((safe.step pre).2.resolve_left (fun yes => miss yes.1)).2.1
  exact ⟨h.next safe pre (by rw [nextRef,if_neg miss]; exact output),e,
    by rw [← e]; exact (safe.prefix pre).1⟩

theorem Points.valid (h : Points a A U xs) {p : Nat} (m : p ∈ xs.map Prod.fst) :
    ∃ k < (cells A U).length, p = a+32*k := by
  rw [h] at m
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
  exact ⟨_,List.idxOf_lt_length_iff.mpr (mem_cells.mpr (List.mem_append_right A hx)),rfl⟩

omit [DecidableEq X] in
theorem At.head (h : At L R agree pack cap i j U) (li : i < L.length) (rj : j < R.length)
    (eq : agree L[i] R[j] = true) (room : U.length < cap) :
    U ++ [pack L[i] R[j]] <+: goal L R agree pack cap := (h.take li rj eq room).prefix

#print axioms Points.reuse
#print axioms Points.insert
end Uniform2752.JoinBatch
