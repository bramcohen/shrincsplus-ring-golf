import Uniform2754CarrierSlotGroup

/-! Split the requested counts between the first slot and its suffix.
The suffix menu is read at the load after opening the first slot. -/
namespace Uniform2754.CarrierSlot
noncomputable section

def counts (x : Entry) : Index := (marks x.parts,early x.parts,returns x.parts)
def fits (j i : Index) := j.1 ≤ i.1 ∧ j.2.1 ≤ i.2.1 ∧ j.2.2 ≤ i.2.2
instance (j i : Index) : Decidable (fits j i) := by unfold fits; infer_instance
def rest (j i : Index) : Index := (i.1-j.1,i.2.1-j.2.1,i.2.2-j.2.2)
def join (j k : Index) : Index := (j.1+k.1,j.2.1+k.2.1,j.2.2+k.2.2)

theorem join_eq (j k i : Index) : join j k = i ↔ fits j i ∧ k = rest j i := by
  rcases i with ⟨a,b,c⟩
  rcases k with ⟨a',b',c'⟩
  simp only [join,fits,rest,Prod.mk.injEq]
  omega

def next (i : Index) (a : ℕ) (f : ℕ → Index → ℚ) (j : Index) :=
  if fits j i then f (a+j.1) (rest j i) else 0

theorem invoice_cons (x : Entry) (xs : List Entry) (i : Index) :
    invoice i (x::xs) = x.price *
      (if fits (counts x) i then invoice (rest (counts x) i) xs else 0) := by
  change (if index (x::xs) = i then x.price * rowPrice xs else 0) = _
  rw [show index (x::xs) = join (counts x) (index xs) from index_cons x xs]
  by_cases h : fits (counts x) i <;> simp [join_eq,h,invoice,mul_ite]

theorem bucket_cons (F : Schedule) (d : Fin 4) (ds : List (Fin 4)) (a : ℕ) (i : Index) :
    bucket F (d::ds) a i = collect counts Entry.price (F d a) (next i a (bucket F ds)) := by
  unfold bucket collect
  rw [paths]
  apply flat_sum
  intro x
  rw [List.map_map]
  simp only [Function.comp_def,invoice_cons,List.sum_map_mul_left,next]
  split <;> simp [counts]

#print axioms bucket_cons
end
end Uniform2754.CarrierSlot
