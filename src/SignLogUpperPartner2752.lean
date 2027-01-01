import SignLogUpperScan2752

/-! See SignLogUpperScan2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

open ShrincsGolfCandidate.Match (newp)

def agrees (m : ℕ) (x y : Label) : Bool := color m x == color m y

def orient (t : ℕ) (x y : Label) : Label × Label :=
  if t % 2 = 1 then (y,x) else (x,y)

def candidate (t : ℕ) (d r : List Rec) (i : ℕ) :=
  orient t (valOf (slot d (t/2))) (valOf (slot r i))

def partners (t : ℕ) (d r : List Rec) (c : ℕ) :=
  (picks (fun i => (slot r i).tag == (slot d (t/2)).tag) c (r.length-c)).map (candidate t d r)

variable {m t c i : ℕ} {d r : List Rec} {xs ys : List Label}

theorem partners_miss (miss : firstHit
    (fun j => (slot r (c+j)).tag == (slot d (t/2)).tag) (r.length-c) = none) :
    partners t d r c = [] := by
  unfold partners
  rw [picks_miss (p := fun j => (slot r j).tag == (slot d (t/2)).tag) (c := c) miss]
  rfl

theorem partners_hit (hit : firstHit
    (fun j => (slot r (c+j)).tag == (slot d (t/2)).tag) (r.length-c) = some i) :
    partners t d r c = candidate t d r (c+i) :: partners t d r (c+i+1) := by
  unfold partners
  rw [picks_hit (p := fun j => (slot r j).tag == (slot d (t/2)).tag) (c := c)
    (n := r.length) hit]
  rfl

theorem partners_start (a : Shows m d (xs.take (t/2+1))) (b : Shows m r ys)
    (draw : t/2 < xs.length) :
    partners t d r 0 = (ys.filter (fun y => agrees m y xs[t/2])).map (orient t xs[t/2]) := by
  have lt : t/2 < (xs.take (t/2+1)).length := by rw [List.length_take]; omega
  have eq := a.read lt
  rw [List.getElem_take] at eq
  have tag := a.tags (t/2) (by rw [a.length]; exact lt)
  rw [eq] at tag
  unfold partners candidate agrees
  rw [Nat.sub_zero,tag,eq,← b.filter,List.map_map]
  rfl

theorem partners_row
    (a : Shows m d ((if t % 2 = 0 then xs else ys).take (t/2+1)))
    (b : Shows m r ((if t % 2 = 0 then ys else xs).take (t/2+t%2)))
    (draw : t/2 < (if t % 2 = 0 then xs else ys).length) :
    partners t d r 0 = newp (agrees m) xs ys t := by
  rw [partners_start a b draw]
  rcases Nat.mod_two_eq_zero_or_one t with e|e
  · have h : t/2 < xs.length := by simpa [e] using draw
    have eq := newp_even_eq (agrees m) xs ys h
    rw [show 2 * (t/2) = t by omega] at eq
    rw [eq]
    have symm : ∀ x y, agrees m x y = agrees m y x := fun x y => by
      apply Bool.eq_iff_iff.mpr
      unfold agrees
      rw [beq_iff_eq,beq_iff_eq]
      exact eq_comm
    simp only [e,if_true,Nat.add_zero]
    rw [show (fun y => agrees m y xs[t/2]) = (fun y => agrees m xs[t/2] y) from
      funext (fun _ => symm _ _)]
    congr 1
    funext y
    simp [orient,e]
  · have h : t/2 < ys.length := by simpa [e] using draw
    have eq := newp_odd_eq (agrees m) xs ys h
    rw [show 2 * (t/2) + 1 = t by omega] at eq
    rw [eq]
    simp [e,orient]

#print axioms partners_miss
#print axioms partners_hit
#print axioms partners_start
#print axioms partners_row
end Alias29.U2752.LogHeap.Logical.Upper
