import Alias29ContactsPairTapeEq
import Alias29ContactsPairPressure
import Alias29ContactsPairWideSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 11000
section
theorem peakLe (x : ℕ → ℕ) (d e : ℕ) (h : e≤d) : x e ≤ Tape.peak x d := by
  induction d with
  | zero => obtain rfl : e=0 := (by omega); exact le_rfl
  | succ d ih =>
    rw [Tape.peak]
    rcases eq_or_lt_of_le h with rfl|h
    · exact le_max_left _ _
    exact le_max_of_le_right (ih (by omega))

variable (A : Lookup) (h : Complete A) (B : Tape.Rates) (u b q D : ℕ) (v : Window) (i j : Bool)
include h in
theorem chargeLe (hv : validState v q) (p : promote v=v) (d e : ℕ) (he : e≤d) :
    quoteAt u b q v i j (nextBill 6 D false (unpackBill B)) 7 d e ≤
    if d<D then Tape.charge A u b B false false (Tape.flag i j) v.k (classCode v.x v.tx)
        (Tape.clipped (q-v.k-v.x) d (classCode v.y v.ty)) d e
    else Tape.tailCost A u b B (Tape.flag i j) v.k d := by
  have eq : decide (Tape.flag i j=2)=i := by cases i <;> cases j <;> rfl
  rw [←quoteEqLocal A _ _ _ _ _ _ _ _ _ h he,←slabPayEq A h,←actualGain B d q D i j false v hv p]
  split
  · rename_i hd
    rw [Tape.charge,eq,decide_eq_false (not_le.mpr hd)]; exact le_rfl
  rename_i hd
  apply le_trans _ (peakLe _ _ e he)
  rw [Tape.charge,eq,decide_eq_true (le_of_not_gt hd),Bool.false_or,flatGain B]
#print axioms chargeLe
end

variable (A : Lookup) (h : Complete A) (B : Tape.Rates) (u b q D : ℕ) (v : Window) (i j : Bool)
theorem bottomLe (R n : ℕ) (p : 0<R) (P : ℕ → ℕ) :
    paySum n R P ≤ Tape.bottom R P n * R^n := by
  rw [Tape.bottom,seriesAcc]
  exact riseDiv_le _ _ (pow_pos p n)
theorem packedWeight (R z d : ℕ) : z / R^d % R = Radix.unpack R z d := PairedMatrix.field_eq R z d
include h in
theorem priceWide (k : ℕ) (hk : k≤q) :
    fusedRow u b q 2048 (wideBase (q-k)) (wideCode q (q-k)) (origin k) i j
      (nextBill 6 D true (unpackBill B)) 7 ≤ Tape.broad A u b q B (Tape.flag i j) k * fusedDen b q 2048 := by
  apply mixedRow _ _ _ _ _ _ _ _ hk (fun d => orderedTape B d D true)
    (Tape.charge A u b B true true (Tape.flag i j) k 0 0 · 0) (fun d _ => priceTop B d q D i j A u b h k)
  simp only [Tape.broad,packedWeight]
  exact bottomLe _ _ (by decide) _

theorem massEq (hv : validState v q) (p : promote v=v) :
    Tape.localMass u b (q-v.k-v.x) (classCode v.y v.ty) (classCode v.z v.tz) = integerBlock v u b q := by
  have y := keyTag hv.2.1 (congrArg Window.ty p)
  have z := keyTag hv.2.2.1 (congrArg Window.tz p)
  funext E L
  simp only [Tape.localMass,y.1,y.2.1,z.1,z.2.1,integerBlock,blockProduct,spareUnit,boostSpare,one_pow,one_mul]
  split_ifs <;> rfl

include h in
theorem priceLocal (hu : Width u) (hb : b<11) (hv : validState v q) (p : promote v=v) :
    fusedRow u b q (den u b) (capBase v u b q) (capCode v u b q) v i j
      (nextBill 6 D false (unpackBill B)) 7 ≤
    Tape.price A u b q D B (Tape.flag i j) v.k (classCode v.x v.tx) (classCode v.y v.ty)
      (classCode v.z v.tz) * fusedDen b q (den u b) := by
  let L := fun d => Tape.charge A u b B false false (Tape.flag i j) v.k (classCode v.x v.tx)
      (Tape.clipped (q-v.k-v.x) d (classCode v.y v.ty)) d
  apply crowdedRow u b q (capBase v u b q) _ _ _ _ _ D L
    (Tape.tailCost A u b B (Tape.flag i j) v.k) hv le_rfl (fun d => orderedTape B d D false)
    (fun d _ e he => chargeLe A h B u b q D v i j hv p d e he)
  have x := keyTag hv.1 (congrArg Window.tx p)
  simp only [Tape.price,x.1,massEq u b q v hv p,packedWeight,seriesAcc]
  exact bottomLe _ _ (validUnit hu hb).1 _
#print axioms priceWide
#print axioms priceLocal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
