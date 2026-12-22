import Uniform2754LateWeightedFrame
import Uniform2754LateWeightedPolyProof

/-! The integer computation evaluates exactly the same coefficients. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Fast
open Rank

def Factors.val (A : Factors) (C : ℚ) : Tariff := ⟨C,A.U.val,A.H.val,A.Z.val⟩
def Table.val (D : Table) : Grid := ⟨D.L.val,fun k p d f => (D.V k p d f).val⟩

namespace Frame
variable (B : Frame) (C : ℚ)

def val : Stage := ⟨B.A.val C,B.r,B.t,B.D.val,B.k,B.p,B.d,B.f⟩

@[simp] theorem val_P : B.P.val = phi B.r B.t B.D.L.val := by
  unfold P phi
  split <;> simp

@[simp] theorem val_ticket (i : ℕ) :
    (B.ticketAt i).val = ticket B.r B.A.H.val B.A.Z.val i := by
  unfold ticketAt ticket
  split <;> split <;> try split
  all_goals simp

theorem val_go (n : ℕ) (p extra fresh : Bool) (a : Check) :
    (B.go n p extra fresh a).val = (B.val C).go n p extra fresh a := by
  simp only [go,Stage.go,child,val,Factors.val,Table.val,updateFee,ratio,blockFee,
    F.val_times,F.val_divN,F.val_ofN,apply_ite F.val,val_ticket,Nat.cast_one,Nat.cast_ofNat]
  rfl

theorem val_weight (n b : ℕ) : (B.weight n b).val = (B.val C).weight n b := by
  simp [weight,Stage.weight,val,Stage.P,Table.val]

theorem val_rate (pos : 0 < B.D.L.val) (date dist limit : ℕ) :
    (B.rateAt date dist limit).val = (B.val C).rateAt date dist limit := by
  change _ = rates B.r B.t B.A.U.val B.D.L.val date dist limit
  by_cases a : B.t < B.r.start <;> by_cases b : limit ≤ age B.r B.t <;>
    simp [rateAt,rates,pt,a,b,Line.val,F.val_invPos _ pos,div_eq_mul_inv]

theorem val_near (n : ℕ) : (B.near n).val = (B.val C).near n := by
  simp only [near,Stage.near,F.val_times,F.val_plus,F.val_divN,val_go B C,Nat.cast_ofNat,val_P]
  rfl

theorem val_far (n : ℕ) : (B.far n).val = (B.val C).far n := by
  simp only [far,Stage.far,F.val_times,F.val_plus,F.val_divN,val_go B C,
    Nat.cast_pow,Nat.cast_ofNat,val_P]
  rfl

#print axioms val_go
end Frame
end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
