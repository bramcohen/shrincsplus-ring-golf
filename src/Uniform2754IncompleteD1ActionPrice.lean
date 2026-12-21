import Uniform2754IncompleteD1IdleCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
  (m : Marks) (mode : ℕ)

def directMove (s : State) (next : ℕ) (a : Bool) (test : Check) : Move :=
  ⟨next + (if test = .join then 1 else 0),false,a.toNat,
    s.pending || decide (test = .leave),test,1,0,true⟩

def doubleMove (s : State) (next : ℕ) (a b : Bool) : Move :=
  ⟨next,true,a.toNat+b.toNat,s.pending,.skip,1,0,true⟩

theorem priceMove (v : Move) (x e : ℕ) :
    actionCost price r t f s m mode
      {v with weight := modeWeight s.pending (rebate r t s) mode * x, shift := s.center+2+e} =
    (x : ℚ) / 2^e * actionValue price r t f s m v := by
  unfold actionCost reward amount
  change 2^s.center * (((↑(modeWeight s.pending (rebate r t s) mode * x) : ℚ) /
    2^(s.center+2+e) * multiplier price r t s m v) * f (target r t s m v)) * 4 /
    modeWeight s.pending (rebate r t s) mode = _
  unfold actionValue
  have h := (modePositive s.pending (rebate r t s) mode).ne'
  rw [Nat.cast_mul,pow_add,pow_add]
  field_simp
  ring

def directCost (next : ℕ) (a : Bool) (near far : ℕ) :=
  ((near : ℚ) / unit + (far : ℚ) / unit) / 2 *
      actionValue price r t f s m (directMove s next a .skip) +
    (far : ℚ) / unit / 2^(rebate r t s && !s.pending).toNat *
      actionValue price r t f s m (directMove s next a .leave) +
    (near : ℚ) / unit / 2 * actionValue price r t f s m (directMove s next a .join)

theorem directPrice (next : ℕ) (a : Bool) (near far : ℕ) :
    let w := modeWeight s.pending (rebate r t s) mode
    let d := s.center+2
    let vs := [Move.mk next false a.toNat s.pending .skip (w*(near+far)) (d+49) true,
       Move.mk next false a.toNat true .leave (w*far) (d+48+(rebate r t s && !s.pending).toNat) true,
       Move.mk (next+1) false a.toNat s.pending .join (w*near) (d+49) true]
    (vs.map (actionCost price r t f s m mode)).sum = directCost price r t f s m next a near far := by
  dsimp only
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have skip := priceMove price r t f s m mode (directMove s next a .skip) (near+far) 49
  have leave := priceMove price r t f s m mode (directMove s next a .leave) far
    (48+(rebate r t s && !s.pending).toNat)
  have join := priceMove price r t f s m mode (directMove s next a .join) near 49
  unfold directCost
  simp [directMove] at skip leave join ⊢
  rw [Nat.add_assoc (s.center+2) 48]
  rw [skip,leave,join]
  simp only [unit,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  ring

theorem doublePrice (next : ℕ) (a b : Bool) (inner outer : ℕ) :
    let w := modeWeight s.pending (rebate r t s) mode
    actionCost price r t f s m mode
      ⟨next,true,a.toNat+b.toNat,s.pending,.skip,w*inner*outer,s.center+2+96,true⟩ =
    (inner : ℚ) / unit * ((outer : ℚ) / unit) *
      actionValue price r t f s m (doubleMove s next a b) := by
  dsimp only
  rw [Nat.mul_assoc]
  refine (priceMove price r t f s m mode (doubleMove s next a b) (inner*outer) 96).trans ?_
  rw [Nat.cast_mul]
  simp only [unit,Nat.cast_pow,Nat.cast_ofNat]
  ring

#print axioms directPrice
#print axioms doublePrice
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
