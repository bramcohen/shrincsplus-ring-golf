import Uniform2754CarrierSlotRecur

/-! Local, one-slot comparisons suffice at reachable loads. Truncating
above H is safe when the requested final load is at most H. -/
namespace Uniform2754.CarrierSlot
open Finset
noncomputable section
set_option maxHeartbeats 1600000

abbrev Table := Fin 4 → ℕ → List ℕ

def quote (G : Table) (tag : ℕ → Index) (rate : ℕ → ℚ) :
    List (Fin 4) → ℕ → Index → ℚ
  | [],_,i => if (0,0,0) = i then 1 else 0
  | d::ds,a,i => collect tag rate (G d a) (next i a (quote G tag rate ds))

def Paid (H : ℕ) (F : Schedule) (G : Table) (tag : ℕ → Index) (rate : ℕ → ℚ)
    (ds : List (Fin 4)) :=
  ∀ d ∈ ds, ∀ (a : ℕ) (i : Index), a+i.1 ≤ H →
    amount counts Entry.price (F d a) i * 2^52 ≤ amount tag rate (G d a) i

theorem bucket_nn {F : Schedule} (pos : Positive F) (ds : List (Fin 4)) (a : ℕ) (i : Index) :
    0 ≤ bucket F ds a i := by
  apply List.sum_nonneg
  intro _ h
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp h
  unfold invoice
  split
  · exact paths_nn pos hx
  · exact le_rfl

theorem paid_le {H : ℕ} {F : Schedule} {G : Table} {tag : ℕ → Index} {rate : ℕ → ℚ}
    (pos : Positive F) (nn : ∀ w, 0 ≤ rate w)
    (ds : List (Fin 4)) (paid : Paid H F G tag rate ds) (a : ℕ) (i : Index) (fit : a+i.1 ≤ H) :
    bucket F ds a i * 2^(52*ds.length) ≤ quote G tag rate ds a i := by
  induction ds generalizing a i with
  | nil => simp [bucket,paths,invoice,index,rowParts,marks,early,returns,rowPrice,quote]
  | cons d ds ih =>
    rw [bucket_cons,quote]
    unfold collect
    rw [← List.sum_map_mul_right]
    simp only [mul_assoc]
    refine CarrierSlot.compare (key:=counts) (cost:=Entry.price) (xs:=F d a)
      (F:=fun j => next i a (bucket F ds) j * 2^(52*(d::ds).length))
      (tag:=tag) (rate:=rate) (ys:=G d a) (G:=next i a (quote G tag rate ds)) ?_
    intro j
    by_cases h : fits j i
    · have le := h.1
      have localPay := paid d List.mem_cons_self a j (by omega)
      have tail := ih (fun t ht => paid t (List.mem_cons_of_mem d ht))
        (a+j.1) (rest j i) (by simp only [rest]; omega)
      simp only [next,if_pos h,List.length_cons,Nat.mul_succ,pow_add]
      refine le_trans (le_of_eq ?_) (mul_le_mul localPay tail
        (mul_nonneg (bucket_nn pos _ _ _) (by positivity)) (amount_nn (fun x _ => nn x) _))
      ring
    · simp [next,h]

#print axioms paid_le
end
end Uniform2754.CarrierSlot
