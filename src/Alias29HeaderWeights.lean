import Alias29HeaderDual

namespace Alias29.Header
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

/-- Integer coefficients before normalizing the depth-11 weight.
The first loss has multiplicity two due to the final survivors. -/
def poly (q k : ℕ) :=
  let a := k-20
  let b := k-30
  let t1 := (if k < 11 then 0 else k-9) * 2^(k-11)
  let t2 := (a*(a-1)/2 + (a-1)) * 2^(k-22)
  let t3 := (b*(b-1)*(b-2)/6 + (b-1)*(b-2)/2) * 2^(k-33)
  2^k + t2*q*q - (t1*q+t3*q*q*q)

def weight (q i : ℕ) := if i = 0 then 2*poly q 39 else poly q (40-i)

theorem test : ∀ q : Fin 79, ∀ i : Fin 29,
    2*weight q (i.val+2) = weight q (i.val+1) +
      weight q (i.val+12)*q.val + (if i.val = 28 then weight q 40*q.val else 0) := by
  decide +kernel

theorem tailtest : ∀ q : Fin 79, ∀ i : Fin 10,
    2*weight q (30+i.val+1) = weight q (30+i.val) := by
  decide +kernel

theorem positive : ∀ q : Fin 79, ∀ i : Fin 41, 0 < weight q i := by
  decide +kernel

def dual (q : Fin 79) : Dual q.val where
  w := weight q
  initial := rfl
  body i hi := test q ⟨i,hi⟩
  tail i hi := tailtest q ⟨i,hi⟩

end Alias29.Header
