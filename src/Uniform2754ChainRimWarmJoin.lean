import Uniform2754ChainRimWarmKernel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Assignment Signed Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

variable {G : Type} [Fintype G] [DecidableEq G]
def evaluate (d e N R n H c : ℕ) (cs : List Assignment.Block) (a : ℕ → ℚ) (y : ℕ → ℕ → ℚ) :=
  ∑ s ∈ range (e+1), ∑ r ∈ range (d+1),
    if feasible d e s N R r then
      rowEval d e s R r cs (fun k => sleepers (n-(N+R)) (n-(d+e-r)) (H-k-s)) c a (y s)
    else 0

theorem collapse (d N R n H c : ℕ) (cs : List Assignment.Block)
    (A : Vectors) (y : G → Cost × Cost) (M : List G)
    (nd : M.Nodup) (full : M.toFinset = univ) :
    let e := Fintype.card G
    let P := fun (B : Finset G) r => cell d e B.card R r cs A (M.map (resolve y B))
      (fun k => sleepers (n-(N+R)) (n-(d+e-r)) (H-k-B.card)) c
    (∑ i ∈ range 4,postedPart d e N R P i) =
      evaluate d e N R n H c cs (coeff A) (duplex (M.map y)) := by
  intro e P
  have within : ∀ B ∈ (univ : Finset (Finset G)),B.card ∈ range (e+1) :=
    fun B _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ B))
  unfold postedPart evaluate
  rw [sum_comm,←sum_fiberwise_of_maps_to within]
  apply sum_congr rfl
  intro s _
  have eq (B : Finset G) (hb : B ∈ univ.filter (fun B : Finset G => B.card=s)) :
      (∑ i ∈ range 4,∑ r ∈ range (d+1),
         if feasible d e B.card N R r ∧ channel d e B.card=i then P B r else 0) =
      ∑ r ∈ range (d+1), if feasible d e s N R r then
        cell d e s R r cs A (M.map (resolve y B)) (fun k => sleepers (n-(N+R)) (n-(d+e-r)) (H-k-s)) c
      else 0 := by
    have small : channel d e s ∈ range 4 := by
      rw [mem_range]; unfold channel;split_ifs <;> decide
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [P,(mem_filter.mp hb).2]
    by_cases h : feasible d e s N R r <;> simp [h,small]
  rw [sum_congr rfl eq,sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : feasible d e s N R r
  · simp only [if_pos h]
    exact across d s R r cs _ c A y M nd full
  simp [h]

#print axioms collapse
theorem rowCross (N d e s R r n H c : ℕ) (cs : List Assignment.Block) (A Y : ℕ → ℚ)
    (ok : s+r ≤ e) :
    rowEval d e s R r cs (fun k => sleepers (n-(N+R)) (n-(d+e-r)) (H-k-s)) c A Y =
    cross d e s r A Y (kernel (n-(N+R)) s R n H c cs) := by
  have z : d+e-r = d+(e-s-r)+s := by omega
  let K (i : ℕ) (a k : ℕ) := if a=d+(e-s-r) then
    Signed.mix (sleepers (n-(N+R)) (n-(d+(e-s-r)+s)) (H-k-s)) (ChainRim.price c) i else 0
  have h (b : ℕ) : (fun a k => if a=d+(e-s-r) then Assignment.dot e Y
        (Signed.mix (sleepers (n-(N+R)) (n-(d+(e-s-r)+s)) (H-k-s)) (ChainRim.price c)) b else 0) =
      (fun a k => ∑ j ∈ range (e+1),Y j * K (b+j) a k) := by
    funext a k
    by_cases ha : a=d+(e-s-r) <;> simp [K,ha,Assignment.dot]
  simp only [rowEval,cross,z]
  apply sum_congr rfl
  intro i _
  rw [h,←aggregateSum cs _ (fun j a k => Y j * K (i-r+j) a k),mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [aggregateMul cs _ (K _)]
  simp only [kernel,K,Nat.cast_mul]
  ring

theorem pooled (q d e N R n H c : ℕ) (cs : List Assignment.Block) (A : ℕ → ℚ)
    (Y : ℕ → ℕ → ℚ) (lim : N+R ≤ q) :
    evaluate d e N R n H c cs A Y =
    ∑ s ∈ range (e+1), ∑ r ∈ range (d+1),
      if s ≤ R ∧ r ≤ e-s then
        maskedCost q N (kernel (n-(N+R)) s R n H c cs)
          (firstTable q d r A * secondTable q e s r (Y s))
      else 0 := by
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro r hr
  have es := mem_range.mp hs
  have rd := mem_range.mp hr
  by_cases z : s ≤ R ∧ r ≤ e-s
  · rw [if_pos z,maskedCross _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    by_cases h : d+(e-s-r) ≤ N
    · rw [if_pos h,if_pos (show feasible d e s N R r by unfold feasible; omega)]
      exact rowCross N _ _ _ _ _ _ _ _ _ _ _ (by omega)
    rw [if_neg h,if_neg (show ¬feasible d e s N R r by unfold feasible; omega)]
  rw [if_neg z,if_neg (show ¬feasible d e s N R r by unfold feasible; omega)]

theorem laneProduct (q d e N R n H c : ℕ) (cs : List Assignment.Block) (A : ℕ → ℚ)
    (Y : ℕ → ℕ → ℚ) (w v : ℚ) (lim : N+R ≤ q) (hd : d ≤ q) :
    w * (v * evaluate d e N R n H c cs A Y) =
      ∑ s ∈ range (R+1), ∑ r ∈ range (q+1),maskedCost q N (kernel (n-(N+R)) s R n H c cs)
        (leftLane q d r w A * rightLane q e s r v Y) := by
  rw [pooled q d e N R n H c cs A Y lim]
  simp only [mul_sum]
  let F := fun s => ∑ r ∈ range (q+1),maskedCost q N (kernel (n-(N+R)) s R n H c cs)
        (leftLane q d r w A * rightLane q e s r v Y)
  have hF : ∑ s ∈ range (R+1), F s = ∑ s ∈ range (e+1), if s ≤ R then F s else 0 := by
    rw [← sum_filter]
    symm
    apply sum_subset
    · intro s hs
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)
    intro s hs h
    have he' : e<s := by simp at h hs; omega
    unfold F
    apply sum_eq_zero
    intro r _
    simp [rightLane,show ¬s+r ≤ e by omega,maskedCost]
  rw [hF]
  apply sum_congr rfl
  intro s hs
  by_cases hR' : s≤R
  case neg => simp [hR']
  rw [if_pos hR']
  unfold F
  have es := mem_range.mp hs
  rw [←sum_subset (range_mono (Nat.succ_le_succ hd)) (f := fun r =>
    maskedCost q N (kernel (n-(N+R)) s R n H c cs) (leftLane q d r w A * rightLane q e s r v Y))
    (by intro r _ nr; simp [leftLane,show ¬r≤d by simpa using nr,maskedCost])]
  apply sum_congr rfl
  intro r hr
  have rd : r ≤ d := by simpa using hr
  by_cases z : r ≤ e-s
  · simp only [if_pos (And.intro hR' z),leftLane,rightLane,if_pos rd,
      if_pos (show s+r ≤ e by omega)]
    rw [mul_mul_mul_comm,←map_mul,maskedScale,mul_assoc]
  simp [z,rightLane,show ¬s+r ≤ e by omega,maskedCost]

theorem joined {U V : Type} (I : Finset U) (J : Finset V)
    (q N R n H c : ℕ) (cs : List Assignment.Block) (lim : N+R ≤ q)
    (d : U → ℕ) (e : V → ℕ) (w : U → ℚ) (v : V → ℚ)
    (A : U → ℕ → ℚ) (Y : V → ℕ → ℕ → ℚ)
    (hd : ∀ i ∈ I,d i ≤ q) :
    (∑ i ∈ I, ∑ j ∈ J,w i * (v j * evaluate (d i) (e j) N R n H c cs (A i) (Y j))) =
      ∑ s ∈ range (R+1), ∑ r ∈ range (q+1),maskedCost q N (kernel (n-(N+R)) s R n H c cs)
        ((∑ i ∈ I,leftLane q (d i) r (w i) (A i)) *
         (∑ j ∈ J,rightLane q (e j) s r (v j) (Y j))) := by
  simp only [sum_mul,maskedSum]
  simp only [mul_sum,maskedSum]
  simp_rw [sum_comm (s := range (q+1)) (t := I)]
  rw [sum_comm (s := range (R+1))]
  apply sum_congr rfl
  intro i hi
  simp_rw [sum_comm (s := range (q+1)) (t := J)]
  rw [sum_comm (s := range (R+1))]
  apply sum_congr rfl
  intro j hj
  exact laneProduct q _ _ _ _ _ _ _ cs _ _ _ _ lim (hd i hi)

