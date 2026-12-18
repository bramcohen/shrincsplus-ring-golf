import Alias29ContactsPairTape
import Alias29ContactsPairStrideProof
import Alias29ContactsPairPackedCheck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 11000
variable (B : Tape.Rates) (d q D : ℕ) (i j w : Bool)
def unpackBill (w : Bool) : Bill := fun i j v =>
  Tape.guarded B w (Tape.flag i j) v.k (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz)
theorem flatTape : Paired.flat (unpackBill B) := by intro i j v; rfl
theorem orderedTape : orderedBill (nextBill 6 D w (unpackBill B) d) := by
  intro i v
  cases i
  · exact Nat.le_max_left _ _
  exact le_rfl

theorem keyTag {a t : ℕ} (ha : within a t) (h : liftTag a t=t) :
    Tape.size (classCode a t)=a ∧ Tape.tag (classCode a t)=t ∧ classCode a t<9 := by
  have z := promoteClass ha
  rw [h] at z
  exact ⟨z.2.1,z.2.2,z.1⟩

variable (v : Window)
theorem actualGain (h : validState v q) (p : promote v=v) :
  Tape.gain B (w || decide (D≤d)) (Tape.flag i j) (v.k+d) (classCode v.x v.tx)
    (Tape.clipped (q-v.k-v.x) d (classCode v.y v.ty)) =
  reward q v d i j (nextBill 6 D w (unpackBill B) d) := by
  have a : liftTag v.x v.tx=v.tx := congrArg Window.tx p
  have y := keyTag h.2.1 (congrArg Window.ty p)
  funext o t s
  have eq : (if o then 2 else if Tape.flag i j≠0 ∨ t=2 then 1 else 0) =
      Tape.flag o (i || j || o || decide (t=2)) := by
    cases i <;> cases j <;> cases o <;> by_cases ht : t=2 <;> simp [Tape.flag,ht]
  have e : ((w || decide (D≤d)) || decide (6 ≤ s))=route 6 D w d s := by
    simp only [route,Bool.or_assoc];congr 1;exact Bool.or_comm _ _
  simp only [Tape.gain,eq,e,Tape.clipped,y.1,y.2.1,reward,nextBill,advanceWindow,unpackBill,
    promote,a,show q-v.k-v.x-d=q-v.x-(v.k+d) by omega]
  rfl

theorem flatGain (f a x y : ℕ) :
    Tape.gain B true f a x y = Tape.gain B true f a 0 0 := by rfl

theorem priceTop (A : Lookup) (u b : ℕ) (h : Complete A) (k : ℕ) :
    mixedHead u b q k i j (nextBill 6 D true (unpackBill B)) 7 d ≤
      Tape.charge A u b B true true (Tape.flag i j) k 0 0 d 0 * costUnit b (k+d) := by
  have e : decide (Tape.flag i j=2)=i := by cases i <;> cases j <;> rfl
  rw [Tape.charge,e,slabPayEq A h]
  have y : Tape.gain B true (Tape.flag i j) (k+d) 0 0 =
      reward q (origin k) d i j (nextBill 6 D true (unpackBill B) d) := by
    funext o t s
    have eq : (if o then 2 else if Tape.flag i j≠0 ∨ t=2 then 1 else 0) =
        Tape.flag o (i || j || o || decide (t=2)) := by
      cases i <;> cases j <;> cases o <;> by_cases ht : t=2 <;> simp [Tape.flag,ht]
    simp only [Tape.gain,eq];rfl
  rw [y]
  exact quoteEqWide A _ _ _ _ _ _ _ h k
#print axioms actualGain
#print axioms priceTop
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
