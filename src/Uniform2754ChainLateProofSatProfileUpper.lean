import Uniform2754ChainLateProofSatGroupUpper
import Uniform2754ChainLateProofSatCodes

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open _root_.Uniform2754.DirectKernel

/-- A packed group can be checked one row at a time. Only the current
row needs an identification of its profile with its actual schedule. -/
theorem compactProfileUpper {G : ℕ} (bits top u b n k cut unit : ℕ)
    (L : List Packed.Pair) (f H : ℕ → ℕ → ℕ) (v : ℕ) {z : ℕ} (g : Fin G)
    (hb : 0 < bits) (size : L.length ≤ n) (hk : k+top ≤ n) (lo : top < min (n+1) cut)
    {cap : ℕ} (hv : ∀ d < top+1, ∀ e < top+1,
      _root_.Uniform2754.DirectKernel.scaled (den u b) (16*radix b) top f d e ≤ cap)
    (small : ∀ j < G, 2*cap * profileMass (den u b / 2048) (num u b)
      (_root_.Uniform2754.DirectKernel.slice 17 j v) < 2^bits)
    (skip : ∀ d < min (n+1) cut, top < d → ∀ e ≤ d,
      _root_.Uniform2754.DirectKernel.weightAt L.get n (Packed.base L) d e = 0)
    (bound : ∀ d ≤ top, ∀ e ≤ d,
      _root_.Uniform2754.DirectKernel.weightAt L.get n (Packed.base L) d e ≠ 0 →
        H e (d-e) ≤ f d e * unit)
    (key : L = profile (den u b / 2048) (num u b)
      (_root_.Uniform2754.DirectKernel.slice 17 g.val v))
    (checked : grab bits ((top+1)*(top+1)) G
      (_root_.Uniform2754.DirectKernel.collect bits top (den u b) (16*radix b) f *
       packCodes bits (top+1) (den u b / 2048) (num u b) G v) = z) :
    compact u b n k L cut H ≤
      (den u b)^(n-top) * (16*radix b)^(n-k-top) *
      _root_.Uniform2754.DirectKernel.slice (bits*((top+1)*(top+1))) g.val z * unit := by
  subst L
  rw [packCodes_eq] at checked
  refine compactGroupUpper bits top u b n k cut unit
    (fun j => profile (den u b / 2048) (num u b)
      (_root_.Uniform2754.DirectKernel.slice 17 j.val v))
    f (fun _ => H) _ g size hk lo hv ?_ skip bound ?_ checked
  · intro j
    have e := small j.val j.isLt
    rw [profileMass_eq] at e
    exact e
  intro j
  rw [←profile_eq _ _ _ _ _ hb (by omega)]
  exact weights_eq ..

#print axioms compactProfileUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
