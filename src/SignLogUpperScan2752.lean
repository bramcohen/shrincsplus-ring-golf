import SignLogUpperFront2752
import SignLogUpperQueries2752

/-! Stable partner selection. See SignLogUpperScan2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def picks (p : ℕ → Bool) (c n : ℕ) := (List.range' c n).filter p

variable {p : ℕ → Bool} {c n i : ℕ}

theorem picks_empty (skip : ∀ j < n, p (c+j) = false) : picks p c n = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp ha
  rw [Nat.one_mul,skip j hj]
  decide

theorem picks_miss (miss : firstHit (fun j => p (c+j)) n = none) : picks p c n = [] :=
  picks_empty ((firstHit_none _ _).mp miss)

theorem picks_hit (hit : firstHit (fun j => p (c+j)) (n-c) = some i) :
    picks p c (n-c) = (c+i) :: picks p (c+i+1) (n-(c+i+1)) := by
  obtain ⟨lt,skip,yes⟩ := (firstHit_some _ _ _).mp hit
  have eq : List.range' c (n-c) =
      List.range' c i ++ (c+i) :: List.range' (c+i+1) (n-(c+i+1)) := by
    rw [show n-c = i + (n-(c+i+1)+1) by omega,← List.range'_append_1]
    rfl
  unfold picks
  rw [eq,List.filter_append,show (List.range' c i).filter p = [] from picks_empty skip,
    List.filter_cons,if_pos yes]
  rfl

def slot (rs : List Rec) (i : ℕ) := rs.getD i ⟨0,0,0,0,0,0⟩
def valOf (r : Rec) : Label := ⟨value r,by unfold value; omega⟩
def shade (m : ℕ) (x : Label) := x.val % 2^120 % m
def color (m : ℕ) (x : Label) := BitVec.ofNat 32 (shade m x)
structure Shows (m : ℕ) (rs : List Rec) (xs : List Label) : Prop where
  values : rs.map valOf = xs
  tags : ∀ i, i < rs.length → (slot rs i).tag = color m (valOf (slot rs i))

variable {m : ℕ} {rs : List Rec} {xs : List Label}

theorem slot_eq (lt : i < rs.length) : slot rs i = rs[i] := by
  simp [slot,List.getD,List.getElem?_eq_getElem lt]

theorem slots_range (rs : List Rec) : (List.range rs.length).map (slot rs) = rs := by
  apply List.ext_getElem (by simp)
  intro j _ hj
  rw [List.getElem_map,List.getElem_range,slot_eq hj]

theorem Shows.length (a : Shows m rs xs) : rs.length = xs.length := by
  rw [← a.values,List.length_map]

theorem Shows.read (a : Shows m rs xs) (lt : i < xs.length) :
    valOf (slot rs i) = xs[i] := by
  obtain ⟨rfl,tags⟩ := a
  rw [List.getElem_map,slot_eq (by simpa using lt)]

theorem Shows.filter (a : Shows m rs xs) (b : BitVec 32) :
    (picks (fun j => (slot rs j).tag == b) 0 rs.length).map (fun j => valOf (slot rs j)) =
      xs.filter (fun x => color m x == b) := by
  have eq : (List.range rs.length).map (fun j => valOf (slot rs j)) = xs := by
    change (List.range rs.length).map (valOf ∘ slot rs) = xs
    rw [← List.map_map (f := slot rs) (g := valOf),slots_range,a.values]
  rw [← eq,List.filter_map,picks,← List.range_eq_range']
  congr 1
  apply List.filter_congr
  intro i hi
  rw [a.tags i (List.mem_range.mp hi)]
  rfl

#print axioms picks_empty
#print axioms picks_miss
#print axioms picks_hit
#print axioms slot_eq
#print axioms slots_range
#print axioms Shows.length
#print axioms Shows.read
#print axioms Shows.filter
end Alias29.U2752.LogHeap.Logical.Upper
