import Uniform2752InteriorJointTrim

/-! JointFieldWords2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
def digitsOf (l : List (Nat × Nat)) : List Atom := l.map fun p => (0,p.2,p.1)
def lanes (z : List Nat) := digitsOf z.zipIdx
def encode (s : Nat) (xs : List Atom) := mass (emit (2^s) xs) 0 0
def coeffAt (xs : List Atom) (i : Nat) := mass (counts i xs) 0 0
def times (a : Nat) (xs : List Atom) := xs.map fun x => (x.1,x.2.1,a*x.2.2)

private theorem hitZero (j : Nat) : hit j 0 0 = 1 := by simp [hit]

theorem lanePrice (s : Nat) (z : List Nat) :
    (z.zipIdx.foldl (fun x p => x + (p.1 <<< (s*p.2))) 0, z.foldl (· + ·) 0) =
      (encode s (lanes z),weight (lanes z)) := by
  have word (l : List (Nat × Nat)) (a : Nat) :
      l.foldl (fun x p => x + (p.1 <<< (s*p.2))) a = a + encode s (digitsOf l) := by
    induction l generalizing a with
    | nil => simp [digitsOf,encode,mass,emit]
    | cons p l ih =>
      rw [List.foldl_cons,ih]
      simp [digitsOf,encode,mass,emit,hitZero,Nat.shiftLeft_eq,Nat.pow_mul,Nat.add_assoc]
  have total (l : List Nat) (a k : Nat) : l.foldl (· + ·) a = a + weight (digitsOf (l.zipIdx k)) := by
    induction l generalizing a k with
    | nil => simp [digitsOf,weight]
    | cons x l ih =>
      rw [List.foldl_cons,ih _ (k+1)]
      simp [digitsOf,weight,Nat.add_assoc]
  rw [word,total _ _ 0,Nat.zero_add,Nat.zero_add]
  rfl

private theorem before (z : List Nat) (i k : Nat) (h : i < k) :
    coeffAt (digitsOf (z.zipIdx k)) i = 0 := by
  induction z generalizing k with
  | nil => simp [coeffAt,mass,counts,digitsOf]
  | cons x z ih =>
    have e := ih (k+1) (by omega)
    simp [digitsOf,coeffAt,mass,counts,hitZero,show k ≠ i by omega] at e ⊢
    exact e

theorem laneAt (z : List Nat) (i : Nat) : coeffAt (lanes z) i = z.getD i 0 := by
  suffices e : ∀ k, coeffAt (digitsOf (z.zipIdx k)) (k+i) = z.getD i 0 by
    simpa [lanes] using e 0
  intro k
  induction z generalizing k i with
  | nil => simp [digitsOf,coeffAt,mass,counts,List.getD]
  | cons x z ih =>
    cases i with
    | zero =>
      have e := before z k (k+1) (by omega)
      simp [digitsOf,coeffAt,mass,counts,hitZero,List.getD] at e ⊢
      exact e
    | succ i =>
      have e := ih i (k+1)
      rw [show k+(i+1) = k+1+i by omega]
      simp [digitsOf,coeffAt,mass,counts,hitZero,List.getD,show k ≠ k+1+i by omega] at e ⊢
      exact e
#print axioms laneAt
#print axioms lanePrice

theorem encodeAdd (s : Nat) (xs ys : List Atom) :
    encode s (xs ++ ys) = encode s xs + encode s ys := by simp [encode,mass,emit]
theorem weightAdd (xs ys : List Atom) :
    weight (xs ++ ys) = weight xs + weight ys := by simp [weight]
theorem coeffAdd (xs ys : List Atom) (i : Nat) :
    coeffAt (xs ++ ys) i = coeffAt xs i + coeffAt ys i := by simp [coeffAt,mass,counts]

theorem encodeTimes (s a : Nat) (xs : List Atom) :
    encode s (times a xs) = a * encode s xs := by
  induction xs with
  | nil => simp [times,encode,mass,emit]
  | cons x xs ih =>
    simp only [times,encode,mass,emit,List.map_cons,List.sum_cons,hitZero,Nat.one_mul] at ih ⊢
    rw [ih,Nat.mul_add,Nat.mul_assoc]

theorem weightTimes (a : Nat) (xs : List Atom) : weight (times a xs) = a * weight xs := by
  induction xs with
  | nil => simp [weight,times]
  | cons x xs ih =>
    simp only [weight,times,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Nat.mul_add]

theorem coeffTimes (a : Nat) (xs : List Atom) (i : Nat) :
    coeffAt (times a xs) i = a * coeffAt xs i := by
  induction xs with
  | nil => simp [times,coeffAt,mass,counts]
  | cons x xs ih =>
    simp only [times,coeffAt,mass,counts,List.map_cons,List.sum_cons,hitZero,Nat.one_mul] at ih ⊢
    rw [ih,Nat.mul_add]
    split <;> simp
#print axioms encodeAdd
#print axioms weightAdd
#print axioms coeffAdd
#print axioms encodeTimes
#print axioms weightTimes
#print axioms coeffTimes
end Uniform2752InteriorBandCore.Exact
