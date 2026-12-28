import Uniform2752JoinStore

/-! Batch order at the lower machine's nested loop. The right cursor
can be exactly at the end of its row. The output prefix counts matches,
while the two input cursors count comparisons. -/

namespace Uniform2752.JoinBatch
open Uniform2752.JoinReuse Uniform2752.JoinPairs Uniform2752.JoinStore
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {V X : Type} [Inhabited V] (L R : List V) (agree : V → V → Bool)
  (pack : V → V → X)

/-- Unvisited pairs when x29 points to row i and x31 to column j. -/
def unvisited (i j : Nat) :=
  let ok := atPair L R agree
  rows ok [i] ((List.range R.length).drop j) ++
    rows ok ((List.range L.length).drop (i+1)) (List.range R.length)

def rest (i j : Nat) := (unvisited L R agree i j).map (atPair L R pack)

def goal (cap : Nat) := (payloads L R agree pack true).take cap

structure At (cap i j : Nat) (U : List X) : Prop where
  bound : U.length ≤ cap
  split : U ++ (rest L R agree pack i j).take (cap-U.length) = goal L R agree pack cap

private theorem range_step {i n : Nat} (lt : i < n) :
    (List.range n).drop i = i :: (List.range n).drop (i+1) := by
  conv => lhs; rw [List.drop_eq_getElem_cons (by simpa using lt)]
  simp

theorem start (cap : Nat) (live : 0 < L.length) :
    At L R agree pack cap 0 0 [] := by
  refine ⟨by simp,?_⟩
  have e : List.range L.length = 0 :: (List.range L.length).drop 1 := by
    simpa using range_step live
  unfold goal payloads order rest unvisited
  simp only [if_true,List.drop_zero,List.length_nil,Nat.sub_zero,List.nil_append]
  conv => rhs; rw [e]
  simp [rows]

variable {L R agree pack} {i j cap : Nat} {U : List X}

theorem At.prefix (h : At L R agree pack cap i j U) :
    U <+: goal L R agree pack cap := ⟨_,h.split⟩

theorem At.full (h : At L R agree pack cap i j U) (stop : U.length = cap) :
    U = goal L R agree pack cap := by simpa only [stop,Nat.sub_self,List.take_zero,List.append_nil] using h.split

private theorem end_range (n : Nat) : (List.range n).drop n = [] :=
  List.drop_eq_nil_of_le (by simp)

theorem At.last (h : At L R agree pack cap i j U) (endRow : j = R.length)
    (endList : i+1 = L.length) : U = goal L R agree pack cap := by
  simpa [rest,unvisited,endRow,endList,end_range,rows] using h.split

theorem At.reset (h : At L R agree pack cap i j U) (endRow : j = R.length)
    (more : i+1 < L.length) : At L R agree pack cap (i+1) 0 U := by
  refine ⟨h.bound,?_⟩
  have eq : rest L R agree pack i j = rest L R agree pack (i+1) 0 := by
    simp [rest,unvisited,endRow,end_range,range_step more,rows]
  rw [← eq,h.split]

theorem compare (li : i < L.length) (rj : j < R.length) :
    rest L R agree pack i j =
      if agree L[i] R[j] then pack L[i] R[j] :: rest L R agree pack i (j+1)
      else rest L R agree pack i (j+1) := by
  unfold rest unvisited
  rw [range_step rj]
  by_cases eq : agree L[i] R[j] = true <;>
    simp [rows,atPair,List.getElem?_eq_getElem li,List.getElem?_eq_getElem rj,eq]

theorem At.skip (h : At L R agree pack cap i j U) (li : i < L.length) (rj : j < R.length)
    (ne : agree L[i] R[j] = false) : At L R agree pack cap i (j+1) U := by
  have eq := h.split
  rw [compare li rj,ne,if_neg (by decide)] at eq
  exact ⟨h.bound,eq⟩

theorem At.take (h : At L R agree pack cap i j U) (li : i < L.length) (rj : j < R.length)
    (eq : agree L[i] R[j] = true) (room : U.length < cap) :
    At L R agree pack cap i (j+1) (U ++ [pack L[i] R[j]]) := by
  have e := h.split
  rw [compare li rj,if_pos eq,
    show cap-U.length = (cap-(U.length+1))+1 by omega,List.take_succ_cons] at e
  exact ⟨by simp;omega,by simpa only [List.length_append,List.length_singleton,List.append_assoc,
    List.singleton_append] using e⟩

#print axioms start
#print axioms At.take
end Uniform2752.JoinBatch
