import Alias29ContactsPairHomogeneous
import Alias29ContactsPairFactory
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {u b : ℕ} {p : Pick H} {w : Window} (m : Mask) (f : Fin 4 → Bool) (v : Bool)
  (d : Mask) (F : ℕ → ℚ)
def normalizedPrice (g : H → Status) (u b : ℕ) (p : Pick H) :=
  sumRaw g u b f m p v (fun r z => avg (fun a => Masks.ind (matchesMask b d r z a)) * F (stays r)) /
    (radix b:ℚ)^Fintype.card H

theorem shortPrice (h : weight g u b p ≠ 0) (r : Fits b g w)
    (l : populationSize w.k (load p) ≤ Fintype.card H) :
    normalizedPrice m f v d F g u b p = normalizedPrice m f v d F
      (factoryGroup w.k (load p)) u b (factoryPick w.k (load p)) := by
  let T := factoryGroup w.k (load p)
  let L := factoryPick w.k (load p)
  let A := populationSize w.k (load p)
  let q := Fintype.card H
  let N := (16*radix b)^(q-A)
  have eq (X : ℕ) :
      (pack X (units g u b f m p v d) (degreeOf g u b f m):ℚ) =
      N * (pack X (units T u b f m L v d) (degreeOf T u b f m):ℚ) := by
    rw [←powerEq,←powerEq,matrixEq h r,factoryMatrix,matrixDrop _ _ _ _ _ _ _ _ _ X l]
    simp [N,q,A]
  have bnd (i : Evidence T u b f m) : degreeOf T u b f m i < q+1 := by
    have t := shortDegree T u b f m i
    rw [(counts w.k (load p)).1] at t
    exact lt_of_lt_of_le t (Nat.succ_le_succ l)
  have t := packHomogeneous (q+1) _ _ _ _ N (shortDegree g u b f m) bnd eq F
  rw [normalizedPrice,normalizedPrice,integral,integral,t,(counts w.k (load p)).1]
  have hd : (radix b:ℚ) ≠ 0 := by exact_mod_cast (limits b).1.ne'
  have y : (16:ℚ)^q = 16^(q-A)*16^A := by rw [←pow_add,Nat.sub_add_cancel l]
  have z : (radix b:ℚ)^q = (radix b)^(q-A)*(radix b:ℚ)^A := by rw [←pow_add,Nat.sub_add_cancel l]
  rw [y,z]
  simp only [N,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  field_simp
  rw [mul_assoc,mul_comm]
#print axioms shortPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
