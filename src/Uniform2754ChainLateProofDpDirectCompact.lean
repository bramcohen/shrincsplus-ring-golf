import Uniform2754ChainLateProofDpDirectPrice
import Uniform2754ChainPrefixProofTriangle

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Finset Contacts Paths
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

/-- Check one weighted branch. The table supplies split values after
division by a common unit. Terms with zero weight need no value. -/
theorem compactUpper (bits top u b n k cut unit : ℕ) (L : List Packed.Pair)
    (f H : ℕ → ℕ → ℕ) (size : L.length ≤ n) (hk : k+top ≤ n)
    (lo : top < min (n+1) cut)
    {cap : ℕ} (hv : ∀ d < top+1, ∀ e < top+1,
      _root_.Uniform2754.DirectKernel.scaled (den u b) (16*radix b) top f d e ≤ cap)
    (small : cap * Packed.value L 1 1 < 2^bits)
    (skip : ∀ d < min (n+1) cut, top < d → ∀ e ≤ d,
      _root_.Uniform2754.DirectKernel.weightAt L.get n (Packed.base L) d e = 0)
    (bound : ∀ d ≤ top, ∀ e ≤ d,
      _root_.Uniform2754.DirectKernel.weightAt L.get n (Packed.base L) d e ≠ 0 →
      H e (d-e) ≤ f d e * unit) :
    compact u b n k L cut H ≤
    (den u b)^(n-top) * (16*radix b)^(n-k-top) *
      _root_.Uniform2754.DirectKernel.slice bits ((top+1)*(top+1)-1)
        (_root_.Uniform2754.DirectKernel.collect bits top (den u b) (16*radix b) f *
          Packed.value L ((2^bits)^(top+2)) ((2^bits)^(top+1))) * unit := by
  have point (s t : ℕ) : countPoint L.get s t = Packed.value L s t := Packed.point L s t
  have codeEq : code L.get n (Packed.base L) = Packed.packed L n := Packed.point L _ _
  have base : countPoint L.get 1 1 < Packed.base L := by
    rw [point, Packed.base]
    exact Nat.lt_succ_self _
  have h := _root_.Uniform2754.DirectKernel.priceBound bits top (min (n+1) cut) n k
    (den u b) (16*radix b) (Packed.base L) unit L.get f (fun d e => H e (d-e))
    (by simpa using size) hk lo base hv (by rw [point]; exact small) skip bound
  rw [point] at h
  refine le_trans (le_of_eq ?_) h
  unfold compact
  refine sum_congr rfl fun d _ => ?_
  unfold batchRow
  refine congrArg (_ * ·) (sum_congr rfl fun e he => ?_)
  have ee : k+e+(d-e) = k+d := by have := mem_range.mp he; omega
  rw [Packed.bump, ee, _root_.Uniform2754.DirectKernel.weightAt, codeEq]
  rfl

#print axioms compactUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
