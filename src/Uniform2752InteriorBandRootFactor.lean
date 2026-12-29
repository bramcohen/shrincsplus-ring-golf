import Uniform2752InteriorBandUpperRoot

/-! The maximum over root columns covers each column's
required scaled numerator. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
open Uniform2752InteriorBandValue Uniform2752InteriorBandPrice
set_option autoImplicit false

def scale (K : Consts) (T : Tariff) (x : List ℕ) (h : ℕ) :=
  maxList (T.columns.zipIdx.map fun p =>
    let r := p.2 + 1
    root (cdiv (unpackMax p.1 x * (K.alpha * K.prices)^r) (h * K.common^r)) r)

theorem scale_ge (K : Consts) (T : Tariff) (x : List ℕ) (h : ℕ)
    (pos : 0 < h) (common : 0 < K.common)
    {C : Column} {i : ℕ} (mem : (C,i) ∈ T.columns.zipIdx) :
    unpackMax C x * (K.alpha * K.prices)^(i+1) ≤
      scale K T x h ^ (i+1) * (h * K.common^(i+1)) := by
  let a := unpackMax C x * (K.alpha*K.prices)^(i+1)
  let d := h * K.common^(i+1)
  have le : root (cdiv a d) (i+1) ≤ scale K T x h := by
    unfold scale
    exact max_mem _ (List.mem_map.mpr ⟨(C,i),mem,rfl⟩)
  have up := upper_root (cdiv a d) (i+1) (by omega)
  exact (ceil_mul a d (mul_pos pos (pow_pos common _))).trans
    (Nat.mul_le_mul_right d (up.trans (Nat.pow_le_pow_left le _)))

theorem at_column (K : Consts) (T : Tariff) (x : List ℕ) (h : ℕ)
    (pos : 0 < h) (common : 0 < K.common)
    (i : ℕ) (lim : i < T.columns.length) :
    unpackMax T.columns[i] x * (K.alpha*K.prices)^(i+1) ≤
      scale K T x h ^ (i+1) * (h * K.common^(i+1)) := by
  apply scale_ge _ _ _ _ pos common
  have hi : i < T.columns.zipIdx.length := by simpa using lim
  exact List.mem_iff_getElem.mpr ⟨i,hi,by simp⟩

#print axioms at_column
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
