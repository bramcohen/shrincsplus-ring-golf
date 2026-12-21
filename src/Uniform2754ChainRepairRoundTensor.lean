import Uniform2754ChainRepairRoundDP

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
open Banks
abbrev Tensor := Nat → Nat → Sheet

/-- The archive uses all masks below nine, a common maximum after that,
and pools all remaining widths starting at sixteen. -/
def row (T : Tensor) (a m : Nat) := T (low a) (if a<9 then m else 0)

def Cover (s : Nat) (g : Goals) (T : Tensor) (lo hi : Nat) :=
  ∀ a, lo ≤ a → a < hi → ∀ m, m<16 → ∀ j, j<9 → ∀ l, l≤j →
    factor s g a m j l ≤ row T a m j l

noncomputable def audit (s : Nat) (g : Goals) (T : Tensor) (lo len : Nat) :=
  sweep (fun t =>
    let a := lo+t
    sweep (fun m => sweep (fun j => sweep (fun l =>
      Nat.ble (weight (fastCoef s g) a m j l) (row T a m j l)) (j+1)) 9) 16) len

theorem audited {s lo hi : Nat} {g : Goals} {T : Tensor}
    (h : audit s g T lo (hi-lo) = true) : Cover s g T lo hi := by
  intro a ha hb m hm j hj l hl
  have z := Nat.le_of_ble_eq_true (swept (swept (swept (swept h (a-lo)
    (by omega)) m hm) j hj) l (Nat.lt_succ_of_le hl))
  rw [show lo+(a-lo)=a by omega, weightEq] at z
  exact z

theorem Cover.join {s lo mid hi : Nat} {g : Goals} {T : Tensor}
    (p : Cover s g T lo mid) (v : Cover s g T mid hi) : Cover s g T lo hi := by
  intro a l h
  by_cases e : a<mid
  · exact p a l e
  · exact v a (by omega) h

theorem Cover.bulk {s q a j l : Nat} {g : Goals} {T : Tensor}
    (p : Cover s g T 0 (q+1)) (e : 9 ≤ a) (u : a ≤ q) (hj : j<9) (hl : l≤j) :
    maxBill s g (low a) (high q a) j l ≤ T (low a) 0 j l := by
  apply maxLe
  intro b hb
  apply maxLe
  intro m hm
  have bounds : 9 ≤ low a+b ∧ low a+b ≤ q ∧ low (low a+b)=low a := by
    by_cases ha : a < 16 <;> simp only [low, high, ha, ↓reduceIte] at hb ⊢ <;> split <;> omega
  have z := p (low a+b) (Nat.zero_le _) (by omega) m hm j hj l hl
  rw [row, bounds.2.2, if_neg (by omega)] at z
  exact z

def unpackTensor (f : Nat → Nat) : Tensor := fun a m j l =>
  let k := if a<9 then 16*a+m else 144+(a-9)
  let offset := 672*(j*(j+1)/2+l)
  Nat.mod (Nat.shiftRight (f k) offset) (2^672)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
