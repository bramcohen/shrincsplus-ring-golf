import Uniform2754IncompleteSideDigitVec
import Uniform2754IncompleteSideCostVector
namespace Uniform2754.SideEval.Wide
variable {w n m j x p work shift lo len v : ℕ} {u : ℕ → ℕ}
set_option maxHeartbeats 2000000

theorem packedProduct (hw : 0 < w) (hk : work ≤ w)
    (hl : lo+len ≤ w) (hu : ∀ i < n, u i < 2^(lo+len))
    (skip : ∀ i < n, u i % 2^lo = 0)
    (le : m ≤ n) (ok : guard w m work v = true) :
    product w n work (vec w n u) v lo len =
      vec w m (fun i => digit w i v * u i) := by
  obtain ⟨lim,bound⟩ := (guardIff hw hk).mp ok
  have big := lim.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w le))
  have eq := (vecDigit w n v).trans (Nat.mod_eq_of_lt big)
  conv_lhs => arg 5; rw [←eq]
  rw [productEq hl hk hu (fun i _ => bound i) skip]
  exact shorter le fun i hi => by rw [digitHigh lim hi,zero_mul]

theorem roundedSize (hp : 0 < p) (hi : p ≤ 12) (hs : 15 ≤ shift)
    (hu : x < 32768) (hv : v < 2^work) (a b : ℕ) :
    rounded a b p (2^shift) x v < 2^(work+10) := by
  have z := costSize (j := a) (x := b) hp hi hu hs hv
  rw [pow_add (2:ℕ) (work+10) shift] at z
  have pos : 0 < (2:ℕ)^shift := by positivity
  simp only [rounded,upward,Nat.div_lt_iff_lt_mul pos,Nat.add_sub_assoc
    (show 1 ≤ 2^shift from pos)] at z ⊢
  exact z

def combine (w m work shift j x p v weighted : ℕ) :=
  let a := base j x p
  let s := 2^shift
  let f := upward (a.1*s) a.2
  let g := upward (1000*a.1*s) (a.2*2048*p)
  roundUp w m (work+10) shift (f*v + g*weighted)

theorem combineEq (hp : 0 < p) (hi : p ≤ 12) (hs : 15 ≤ shift)
    (hw : work+10+shift ≤ w) (hu : ∀ i < m, u i < 32768)
    (ok : guard w m work v = true) (j x : ℕ) :
    combine w m work shift j x p v (vec w m (fun i => digit w i v * u i)) =
      vec w m (fun i => rounded j x p (2^shift) (u i) (digit w i v)) := by
  obtain ⟨lim,bound⟩ := (guardIff (by omega : 0 < w) (by omega : work ≤ w)).mp ok
  have e := (vecDigit w m v).trans (Nat.mod_eq_of_lt lim)
  have eq := costsEq (j := j) (x := x) hp hi hs hw hu (fun i _ => bound i)
  dsimp only at eq
  rw [e] at eq
  exact eq

#print axioms packedProduct
#print axioms roundedSize
#print axioms combineEq
end Uniform2754.SideEval.Wide
