import Uniform2754HighSourceOrderedEventOrdEarlyWindow
import Uniform2754HighSourceOrderedEventOrdEarlySkeleton

/-! Check the integer formulas used to enumerate retained nodes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable (bit : ℕ → Bool)

theorem root_val (t : ℕ) : (rootPos bit t).val = Skeleton.root bit t := by
  unfold rootPos Skeleton.root
  cases bit (t-1) <;> decide

theorem next_val (t : ℕ) (x : Position) (d : Bool) :
    (nextPos bit t x d).val = Skeleton.next bit t x.val d := by
  unfold Skeleton.next
  rw [← ZMod.val_natCast]
  apply congrArg (fun z : Position => z.val)
  have h : 2*d.toNat ≤ 2*x.val + 2*(bit t).toNat + 2049 := by
    cases d <;> simp
  rw [Nat.cast_sub h]
  simp only [nextPos,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val,
    show (2049 : Position) = 0 by decide]
  ring

theorem start_val (i : ℕ) (hi : i < 319) :
    (startAt bit i).val = (2049 + 2*(64*high bit+63) - 2*i) % 2049 := by
  rw [← ZMod.val_natCast]
  apply congrArg (fun z : Position => z.val)
  have h : 2*i ≤ 2049 + 2*(64*high bit+63) := by omega
  rw [Nat.cast_sub h]
  simp only [startAt,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show (2049 : Position) = 0 by decide]
  ring

theorem near_val (x : Position) :
    (∃ j : ℤ, -4 ≤ j ∧ j ≤ 5 ∧ x = (j : Position)) ↔ x.val ≤ 5 ∨ 2045 ≤ x.val := by
  constructor
  · rintro ⟨j,hl,hu,rfl⟩
    interval_cases j <;> decide
  rintro (h|h)
  · exact ⟨x.val,by omega,by omega, by simp⟩
  have hu := ZMod.val_lt x
  exact ⟨(x.val : ℤ) - 2049,by omega,by omega,by simp [show (2049 : Position) = 0 by decide]⟩

theorem position_inj : Function.Injective (fun x : Position => x.val) := by
  intro x y h
  exact (ZMod.natCast_zmod_val x).symm.trans
    ((congrArg (fun n : ℕ => (n : Position)) h).trans (ZMod.natCast_zmod_val y))

theorem marked_val (t : ℕ) (x : Position) :
    Skeleton.marked bit t x.val = true ↔ 11 ≤ t ∧ t ≤ 13 ∧ near bit t x := by
  have hz : x.val = 0 ↔ x = 0 := ZMod.val_eq_zero x
  have he : x.val = Skeleton.root bit t ↔ x = rootPos bit t := by
    rw [← root_val]
    exact position_inj.eq_iff
  simp only [Skeleton.marked, Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,
    near,near_val,ne_eq,hz,he]
  tauto

#print axioms marked_val
#print axioms next_val
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
