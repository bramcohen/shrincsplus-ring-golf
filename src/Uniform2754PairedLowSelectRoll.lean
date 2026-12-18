import Uniform2754PairedLowSelectEq
import Uniform2754PairedLowScreen
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.LowRow
open Contacts Paths Finset RapidRank _root_.Alias29.PairLite Tape.P1
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {u q D a : ℕ}
def issued (K : Program) (u q D : ℕ) : ℕ → Tape.Rates
  | 0 => Tape.step registered u 0 q D (Tape.step registered u 1 q D (play K q D 9))
  | 1 => Tape.step registered u 1 q D (play K q D 9)
  | b => play K q D (11-b)
theorem chosen (K : Program) (u q D b : ℕ) (hb : b<11)
    (wide i j : Bool) (v : Window) :
    ∃ z : Bool, (z=false → wide=false) ∧
      unpackBill (issued K u q D b) wide i j v =
      unpackBill (Tape.step registered (bandWidth u b) b q D (issued K u q D (b+1))) z i j v := by
  by_cases h : b<2
  · interval_cases b <;> exact ⟨wide,fun e => e,rfl⟩
  have e : issued K u q D b =
      directOrWide (K b) (Tape.step registered (bandWidth u b) b q D (issued K u q D (b+1))) := by
    obtain ⟨n,rfl⟩ : ∃ n,b=n+2 := ⟨b-2,by omega⟩
    rw [issued,issued,bandWidth,if_neg h,show 11-(n+2)=11-(n+2+1)+1 by omega,play,
      show 10-(11-(n+2+1))=n+2 by omega] <;> omega
  rw [e]
  cases wide
  · by_cases t : K b v.k (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz) = true
    · refine ⟨false,fun _ => rfl,?_⟩
      simp only [unpackBill,Tape.guarded,directOrWide,t,Bool.false_eq_true,if_false,Bool.not_true,
        Bool.or_self]
    refine ⟨true,by simp,?_⟩
    simp [unpackBill,Tape.guarded,directOrWide,t]
  refine ⟨true,by simp,?_⟩
  simp [unpackBill,Tape.guarded,directOrWide]

theorem chosenRoll (hu : Width u) (K : Program) (q D : ℕ) :
    ScreenRoll u q (2^192) 6 D 7 (fun b => unpackBill (issued K u q D b)) := by
  constructor
  · intro w i j v hv a
    apply le_trans (endChecked q _ (by positivity) w i j v hv)
    apply mul_le_mul_of_nonneg_right _ (by unfold totalDen baseEnd;positivity)
    exact Int.ofNat_le.mpr (guardLe q v hv a.2.1 w i j)
  intro b hb wide i j v hv a
  let z := bandWidth u b
  let B := issued K u q D (b+1)
  have hz := bandOK hu b
  obtain ⟨actual,_,e⟩ := chosen K u q D b hb wide i j v
  refine ⟨actual,?_⟩
  rw [bill,e]
  cases actual
  · apply fusedLe z b q (2^192) _ _ _ v i j _ 7 (validUnit hz hb).1 _
    apply le_trans (priceLocal registered registered_ok B z b q D v i j hz hb hv a.2.1)
    apply Nat.mul_le_mul_right
    exact guardedLe (Tape.step registered z b q D B) false i j v.k
      (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz)
  apply le_trans (broadRow (flatTape B) z b q (2^192) 6 D 7 i j v)
  rw [flatTape (Tape.step registered z b q D B) i j v]
  have k : v.k ≤ q := by have := hv.2.2.2;omega
  apply fusedLe z b q (2^192) 2048 _ _ (origin v.k) i j _ 7 (by decide) _
  apply le_trans (priceWide registered registered_ok B z b q D i j v.k k)
  apply Nat.mul_le_mul_right
  exact guardedLe (Tape.step registered z b q D B) true i j v.k 0 0 0

theorem byChosen (k : Fin 3) (D : ℕ) (K : Program)
    (h : Tape.start (Event.width k) q false (issued K (Event.width k) q D 0)
      ≤ a * (Event.width k)^q) : Upper k q a := by
  apply byScreenRoll k (chosenRoll (widthOK k) K q D)
  simp only [Tape.start,seriesAcc,chooseEq] at h
  exact h
#print axioms byChosen
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.LowRow
