import Uniform2752NonceMarkRoute
import Uniform2752ReaderBalance

/-! NonceMarkCapacity2752. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable {sz : Sizes} {K : Type}
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix

open Outer.Joint.ExtMeterB.Seed
namespace MarkCapacity

variable (p : Desk sz) (r : IndexAt sz → Fin 14) (T : IndexAt sz → Answer → Prop)

def Available (s : Snap sz) (e : ℕ) (k : IndexAt sz) : Prop :=
  route s = .inr k ∧ (actionTable2752 (r k)).k ≤ e + 1

theorem act_mark (fit : Admissible r T) (s : Snap sz) (e : ℕ) (w : Answer) :
    (act padding (fun _ => proposal p r T) e s).mark w ↔
      ∃ k, Available r s e k ∧ T k w := by
  rw [act_eq]
  unfold Available
  cases route s with
  | inl j =>
    unfold charged
    split <;> simp [offer,guard_silent,blank]
  | inr k =>
    have fits : FitsRow (offer r T (.inr k)).row (offer r T (.inr k)).target := fit k
    have ticks : (offer r T (.inr k)).rate.k = (actionTable2752 (r k)).k := rfl
    rw [charged,ticks]
    split
    · rename_i h
      rw [Bid.guard _ fits]
      simp [offer,h]
    · rename_i h
      simp [guard_silent,blank,h]

variable {q : ℕ} (v : Fin q → Snap sz) (d : Tape q)

abbrev funds (n : ℕ) := balance padding (proposal p r T) v Desk.labels d n
abbrev tickAt (i : Fin q) := SixBids.choice padding v Desk.labels d (proposal p r T) i

theorem funds_eq (U : IndexAt sz → Answer → Prop) :
    ∀ n ≤ q, funds p r T v d n = funds p r U v d n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    let i : Fin q := ⟨n,hn⟩
    have eq := ih i.isLt.le
    unfold funds at eq ⊢
    rw [SixBids.next_balance padding v Desk.labels d (proposal p r T) i,
        SixBids.next_balance padding v Desk.labels d (proposal p r U) i,
        eq,act_rate p r T U]

theorem tick_rate (U : IndexAt sz → Answer → Prop) (i : Fin q) :
    (tickAt p r T v d i).rate = (tickAt p r U v d i).rate := by
  change (act padding (fun _ => proposal p r T) (funds p r T v d i.val) (v i)).rate =
    (act padding (fun _ => proposal p r U) (funds p r U v d i.val) (v i)).rate
  rw [funds_eq p r T v d U i.val i.isLt.le]
  exact act_rate p r T U _ _

def Edge (k : IndexAt sz) (w : Answer) : Prop :=
  ∃ j : Fin (q-4), Available r (v (idx j))
    (funds p r (fun _ _ => False) v d (idx j).val) k ∧ d (idx j) = w

theorem suffix_iff (fit : Admissible r T) :
    (∃ j : Fin (q-4), (tickAt p r T v d (idx j)).mark (d (idx j))) ↔
      ∃ k w, Edge p r v d k w ∧ T k w := by
  have step (i : Fin q) :
      (tickAt p r T v d i).mark (d i) ↔
      ∃ k, Available r (v i) (funds p r (fun _ _ => False) v d i.val) k ∧ T k (d i) := by
    rw [← funds_eq p r T v d (fun _ _ => False) i.val i.isLt.le]
    exact act_mark p r T fit (v i) (funds p r T v d i.val) (d i)
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨k,hk,t⟩ := (step _).mp h
    exact ⟨k,_,⟨j,hk,rfl⟩,t⟩
  · rintro ⟨k,w,⟨j,hk,rfl⟩,t⟩
    exact ⟨j,(step _).mpr ⟨k,hk,t⟩⟩

#print axioms act_mark
#print axioms funds_eq
#print axioms tick_rate
#print axioms suffix_iff
end MarkCapacity
end
end Uniform2754.Compiler.Tape.ReaderService
