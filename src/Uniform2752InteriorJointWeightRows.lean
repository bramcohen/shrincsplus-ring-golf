import Uniform2752InteriorBandCore

/-! JointWeightRows2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
def fall (P c u d : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => fall P c u d i * (P - (c+(i+d))*u)

theorem fall_le_pow (P c u d i B : Nat) (h : P ≤ B) :
    fall P c u d i ≤ B ^ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [fall, Nat.pow_succ]
    exact Nat.mul_le_mul ih ((Nat.sub_le _ _).trans h)

#print axioms fall_le_pow

def forcedRow (K : Consts) (sites : List Nat) (c force i : Nat) : List Weight :=
  [(force,i,fall (sites.foldl max 0) c K.u 0 i * (K.den / K.u^i))]

def freeRow (K : Consts) (sites : List Nat) (c i : Nat) : List Weight :=
  let scale := fall (sites.foldl max 0) c K.u 1 i *
    (K.order / (i+1)) * K.u^(K.arrivals-(i+1))
  (sites.zipIdx.filter (fun s => c*K.u < s.1)).map
    fun s => (s.2+1, i, (s.1-c*K.u)*scale)

private theorem scan (P c u d : Nat) (f : Nat → Nat → List Weight)
    (z : List (List Weight)) (n : Nat) :
    (List.range n).foldl (fun a i =>
      (a.1 ++ [f i a.2], a.2 * (P - (c+(i+d))*u))) (z,1) =
      (z ++ (List.range n).map (fun i => f i (fall P c u d i)), fall P c u d n) := by
  induction n with
  | zero => simp [fall]
  | succ n ih => simp only [List.range_succ,List.foldl_append,ih,List.foldl_cons,
      List.foldl_nil,List.map_append,List.map_cons,List.map_nil,List.append_assoc,fall]

theorem weightRows (K : Consts) (sites : List Nat) (c force : Nat) :
    weights K sites c force =
      if force ≠ 0 then (List.range K.arrivals).map (forcedRow K sites c force)
      else [(0,0,K.den)] :: (List.range K.arrivals).map (freeRow K sites c) := by
  unfold weights
  dsimp only
  split
  · exact congrArg Prod.fst (scan (sites.foldl max 0) c K.u 0
      (fun i x => [(force,i,x*(K.den/K.u^i))]) [] K.arrivals)
  · exact congrArg Prod.fst (scan (sites.foldl max 0) c K.u 1
      (fun i x => (sites.zipIdx.filter (fun s => c*K.u < s.1)).map
        fun s => (s.2+1, i, (s.1-c*K.u)*(x*(K.order/(i+1))*K.u^(K.arrivals-(i+1)))))
      [[(0,0,K.den)]] K.arrivals)
#print axioms weightRows
end Uniform2752InteriorBandCore.Exact
