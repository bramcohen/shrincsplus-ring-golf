import Uniform2754ChainActiveRole
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
attribute [local instance] kindFinite
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

def boost (k : Pick u b s P) (x : ↥P) (f : Profile) := f (emit k x).shape.first

theorem weighted (u b : ℕ) (s : H → Kind) (P : Finset H) (x : ↥P)
    (f : Profile) (S : Finset ℕ) (y : ↥P → Kind) (j : ℕ) :
    ((∑ t ∈ _root_.Alias29.Transform.box (ChainMask.top (Paths.cap b)),
      ChainMask.weight (Paths.cap b) (Paths.vec b) (fun z => bin (Paths.radix b) z j) t *
        ((∏ r, entries u b (s r.val) (if r=x then f else role 0) S (y r) t:ℕ):ℤ) : ℤ):ℚ) =
      ∑ k : Pick u b s P, if out k = y then
        (∏ e ∈ S, vacantAt (runs k) e) * ↑(raw k false false 0 j * boost k x f) else 0 := by
  let mult (r : ↥P) (k : Options u b (s r.val)) : ℚ :=
    scalar false false 0 S (s r.val) (y r) (move k) *
      ((if r=x then f else role 0) (move k).shape.first:ℚ)
  have h := ChainMask.grouped (Paths.cap b) (Paths.vec b) (H:=↥P)
    (A:=fun r => Options u b (s r.val)) (fun z i => Paths.bounded b z _)
    (fun r k => channel (move k).run) mult (fun z => bin (Paths.radix b) z j)
  refine Eq.trans ?_ (h.symm.trans (sum_congr rfl ?_))
  · simp only [entries,mult,Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_natCast,
      Nat.cast_prod,Nat.cast_sum,Nat.cast_mul]
  intro k _
  have one : (∏ r : ↥P, ((if r=x then f else role 0) (emit k r).shape.first : ℚ)) =
      (boost k x f:ℚ) := by
    rw [prod_eq_single_of_mem x (mem_univ _)]
    · simp [boost]
    intro r _ e
    simp [e,role]
  have eq : (∏ r, mult r (k r)) =
      (if out k = y then (∏ e ∈ S, vacantAt (runs k) e) * (mass k false false 0:ℚ) else 0) *
        (boost k x f:ℚ) := by
    unfold mult
    rw [prod_mul_distrib,←chargeEq]
    simp only [scalarEq]
    exact congrArg (fun z => (∏ r, charge false false 0 S (s r.val) (y r) (emit k r)) * z) one
  rw [eq]
  change (∑ z : ↥P → Fin (Paths.radix b), (bin (Paths.radix b)
    (ChainMask.covered (Paths.cap b) (Paths.vec b) (fun r => channel (runs k r)) z) j:ℚ)) * _ = _
  split
  · simp only [raw,sameRank,Nat.cast_sum,Nat.cast_mul,←mul_sum]
    ring
  simp

theorem weightedSweep (u b : ℕ) (s : H → Kind) (P : Finset H) (x : ↥P) (f : Profile)
    (S : Finset ℕ) (a c j : ℕ) :
    (roleGrid u b s P x f S a c j:ℚ) =
      ∑ k : Pick u b s P, if counts k .one=a ∧ counts k .two=c then
        (∏ e ∈ S, vacantAt (runs k) e)*↑(raw k false false 0 j * boost k x f) else 0 := by
  unfold roleGrid basisGrid
  rw [Int.cast_sum]
  have h (y : ↥P → Kind) := weighted u b s P x f S y j
  simp only [apply_ite (Int.cast (R:=ℚ)),Int.cast_zero,h,distribute]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single_of_mem (out k) (mem_univ _)]
  · simp [counts];rfl
  intro y _ e
  simp [Ne.symm e]

#print axioms weightedSweep
end
end Uniform2754.ChainActive
