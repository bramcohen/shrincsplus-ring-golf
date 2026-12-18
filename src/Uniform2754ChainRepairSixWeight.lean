import Uniform2754ChainRepairSixBand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Fees

def cold (r : Fin 7) (b : Bool) : ℕ := if b then 2^(r.val+1)-1 else 2

def warm (s : ℕ) (d : Fin 4) (r : Fin 7) (b : Bool) :=
  let l := min (if b then 10 else 9) (44-(s+d.val+1))
  (2:ℕ)^(if b then r.val+2 else r.val+1) * 2^(10-l)

theorem coldEq (s : ℕ) (d : Fin 4) (r : Fin 7) (b : Bool) :
    markedFee s (token d r b) 1 false = (cold r b:ℚ) := by
  have f := Wide.Repair.fees r
  cases b
  · simp only [token,markedFee,cold,Bool.false_eq_true,if_false,mul_one,f.1]
  · simp only [token,markedFee,cold,Bool.false_eq_true,if_false,if_true,mul_one,f.2]

theorem dyad (j l : ℕ) (h : l≤10) :
    (2:ℚ)^j / 2^l=((2^j*2^(10-l):ℕ):ℚ)/1024 := by
  have m : (1024:ℚ)=2^(10-l)*2^l := by
    rw [←pow_add,Nat.sub_add_cancel h]
    norm_num
  rw [m]
  push_cast
  field_simp

theorem warmEq (s : ℕ) (d : Fin 4) (r : Fin 7) (b : Bool) :
    markedFee s (token d r b) 1 true=(warm s d r b:ℚ)/1024 := by
  obtain ⟨left,right⟩ := edgeFacts.2.2 r
  cases b <;>
    simp only [markedFee,token,tenth,tenthLag,warm,if_true,Bool.false_eq_true,
      if_false,one_mul,left,right] <;> apply dyad <;> omega

def edgeWarm (s : ℕ) (d : Fin 4) := (2:ℕ)^(10-min 9 (44-(s+d.val+1)))

theorem edgePrice (s : ℕ) (d : Fin 4) :
    markedFee s (fringe d) 1 false=1 ∧
    markedFee s (fringe d) 1 true=(edgeWarm s d:ℚ)/1024 := by
  have a := edgeFacts.1
  have b := edgeFacts.2.1
  constructor
  · simp [markedFee,fringe,a]
  have e := dyad 0 (min 9 (44-(s+d.val+1))) (by omega)
  simpa [fringe,markedFee,tenth,tenthLag,b,edgeWarm] using e
#print axioms warmEq
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

