import Alias29ContactsPairProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800

def matrixPower (u b q k : ℕ) (n : Bool → ℕ) (m : Mask) (f : Fin 4 → Bool)
    (v : Bool) (d : Mask) (X : ℕ) :=
  (16:ℚ)^q * ∑ y : Fin (radix b), ∑ x : Masks.Mask, orientation d x *
      tallyProduct u b q k n m f v (testRank b y x) X

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {u b : ℕ} {p : Pick H} {w : Window} (h : weight g u b p ≠ 0) (r : Fits b g w)
  (m : Mask) (f : Fin 4 → Bool) (v : Bool) (d : Mask)
include h r

theorem matrixEq (X : ℕ) :
    atPower g u b f m p v d X = matrixPower u b (Fintype.card H) w.k (load p) m f v d X := by
  rw [atPower,matrixPower]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [←mul_sum,allLabels f v _ _ h r]

def readPrice (q b : ℕ) (P : ℕ → ℚ) (F : ℕ → ℚ) :=
  let R := ⌊P 1⌋₊ + 1
  extractSum q b R ⌊P R⌋₊ F

theorem sumEq (F : ℕ → ℚ) :
    sumRaw g u b f m p v (fun r z => avg (fun a => Masks.ind (matchesMask b d r z a)) * F (stays r)) =
    readPrice (Fintype.card H) b (matrixPower u b (Fintype.card H) w.k (load p) m f v d) F := by
  unfold readPrice
  apply extraction
  · rw [←matrixEq h r,powerEq,Nat.floor_natCast]
    exact_mod_cast Nat.lt_succ_self _
  simp only [←matrixEq h r,powerEq,Nat.floor_natCast]

def cluster (u b q k : ℕ) (n : Bool → ℕ) (m : Mask) (f : Fin 4 → Bool)
    (d : Mask) (F : ℕ → ℕ → ℚ) :=
  resolve m (fun v a => readPrice q b (matrixPower u b q k n m f v d) (F a))

theorem clusterEq (F : ℕ → ℕ → ℚ) :
    base g u b f m (fun y z => avg (fun a => Masks.ind (matchesMask b d y z a)) *
        F (tagOf m y) (stays y)) p =
      cluster u b (Fintype.card H) w.k (load p) m f d F := by
  rw [peel g u b f m p (fun a y z => avg (fun t => Masks.ind (matchesMask b d y z t)) *
      F a (stays y)),cluster]
  apply congrArg (resolve m)
  funext v a
  exact sumEq h r m f v d (F a)

def stripped (u b q : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (F : Scalar) (x : Bits 4) :=
  ∑ d : Mask, cluster u b q w.k n (needMask i d) (stencil b x) d (fun a s =>
    F (pending d) (paid j d) (advanceWindow w q (w.k+n false+n true) s a)) / (radix b:ℚ)^q

theorem strippedEq (i j : Bool) (F : Scalar) (x : Bits 4) :
    oriented g u b x F w i j p = stripped u b (Fintype.card H) w i j (load p) F x := by
  apply sum_congr rfl
  intro d _
  exact congrArg (· / (radix b:ℚ)^Fintype.card H) (clusterEq h r (needMask i d) (stencil b x) d
    (fun a s => F (pending d) (paid j d)
      (advanceWindow w (Fintype.card H) (w.k+load p false+load p true) s a)))

#print axioms strippedEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
