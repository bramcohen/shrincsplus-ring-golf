import Uniform2754ChainRepairSixPay
import Uniform2754ChainRepairSixCap
import Uniform2754ChainRepairSixWeight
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
attribute [local irreducible] lines active

def due (J : ℕ) (r : Fin 7) := 2^(9-(r.val+1))-2^(9-J)

theorem gapEq (s : ℕ) (d : Fin 4) (p : Choice) :
    gap s d p = due (Wide.Repair.cut s d) p.1 := tokenSize d p.1 p.2 _

def pay (s : ℕ) (d : Fin 4) (g : ℕ) (p : Choice) : Pay :=
  fun b => share g (due (Wide.Repair.cut s d) p.1) *
    (if b then warm s d p.1 p.2 else cold p.1 p.2 * 1024)

def initialPay (s : ℕ) (d : Fin 4) : Pay :=
  fun b => if b then tick * edgeWarm s d else resolution

theorem payOK (s : ℕ) (d : Fin 4) (g : ℕ) (p : Choice) :
    PaidFor s (Wide.Repair.cut s d) g (issue d p) (pay s d g p) := by
  have h : (issue d p).j≠0 := by simp [issue,token];split <;> omega
  intro b
  rw [hit,exactToll,if_neg h]
  have w : (issue d p).credit (Wide.Repair.cut s d) =
      due (Wide.Repair.cut s d) p.1 := gapEq s d p
  rw [w]
  cases b
  · rw [issue,coldEq]
    have e := unitScaled g (due (Wide.Repair.cut s d) p.1) (cold p.1 p.2 * 1024)
    simpa [pay] using e
  rw [issue,warmEq]
  exact unitScaled .. 

theorem initialOK (s : ℕ) (d : Fin 4) (g : ℕ) :
    PaidFor s (Wide.Repair.cut s d) g (fringe d) (initialPay s d) := by
  have z : (fringe d).j=0 := rfl
  have t : (0:ℚ)<tick := by exact_mod_cast tickPos
  have v : (0:ℚ)<resolution := by exact_mod_cast resolutionPos
  intro b
  rw [hit,exactToll,if_pos z,one_mul]
  cases b
  · rw [(edgePrice s d).1]
    change (1:ℚ) ≤ (resolution:ℚ)/resolution
    rw [div_self (ne_of_gt v)]
  rw [(edgePrice s d).2]
  change (_:ℚ) ≤ ((tick*edgeWarm s d:ℕ):ℚ)/resolution
  rw [resolution,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (ne_of_gt t)]
  norm_num

def scale := resolution^2
def single (v : Pay) (t i : ℕ) := if t=1 then onePay v i * resolution else 0
def pair (v w : Pay) (t i : ℕ) := if t=2 then pairPay v w i else 0

theorem singleQuote {J g t i : ℕ} {x : Wide.Ticket} {v : Pay} (a : PaidFor s J g x v) :
    item s J g t i [x] ≤ (single v t i:ℚ)/scale := by
  by_cases e : t=1
  · subst t
    simpa [scale,single] using oneBound a i
  simp [single,item,e,Ne.symm e]

theorem twoQuote {J g t i : ℕ} {x y : Wide.Ticket} {v w : Pay} (a : PaidFor s J g x v)
    (b : PaidFor s J (g-x.credit J) y w) (u : x.j≠0) :
    item s J g t i [x,y] ≤ (pair v w t i:ℚ)/scale := by
  by_cases e : t=2
  · subst t
    simpa [scale,pair] using pairBound a b u i
  simp [pair,item,e,Ne.symm e]
#print axioms payOK
#print axioms twoQuote
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

