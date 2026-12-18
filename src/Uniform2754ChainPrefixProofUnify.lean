import Uniform2754ChainPrefixProofPacked
import Uniform2754ChainPrefixProofCell
import Uniform2754ChainPrefixProofJoint
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed


namespace Packed
open _root_.Alias29.Radix


def value (L : List (Bool → ℕ)) (E T : ℕ) :=
  (L.map (fun r => 1+r false*E+r true*T)).prod
def base (L : List (Bool → ℕ)) := value L 1 1 + 1
def packed (L : List (Bool → ℕ)) (q : ℕ) := value L (base L) (base L ^ (q+1))

theorem point (L : List (Bool → ℕ)) (E T : ℕ) :
    (∏ i, (1+L.get i false*E+L.get i true*T)) = value L E T := by
  unfold value
  conv_rhs => arg 1;arg 2;rw [←List.ofFn_get L]
  rw [List.map_ofFn,List.prod_ofFn]
  rfl

theorem series (L : List (Bool → ℕ)) (q D : ℕ) (h : 0 < D) (l : L.length ≤ q)
    (F : ℕ → ℕ → ℚ) :
    schedule (L.map (fraction D)) F 0 0 = dot q D (base L) (packed L q) F := by
  have z : (∏ i, (1+L.get i false+L.get i true)) < base L := by
    simpa [base,←point] using Nat.lt_succ_self (value L 1 1)
  have e := dotEq D h L.get F q (base L) l z
  rw [show code L.get q (base L) = packed L q from point L _ _] at e
  have a : List.ofFn (fun i => fraction D (L.get i)) = L.map (fraction D) := by
    have t : (List.ofFn L.get).map (fraction D) = L.map (fraction D) := by rw [List.ofFn_get]
    rw [List.map_ofFn] at t
    exact t
  rw [a] at e
  exact e

def amount (q D R Z : ℕ) (G : ℕ → ℕ → ℕ) :=
  ∑ i ∈ range ((q+1)^2), let a := i%(q+1); let l := i/(q+1)
    unpack R Z i * (if a+l ≤ q then D^(q-(a+l))*G a l else 0)

theorem scheduleNat (L : List (Bool → ℕ)) (q D s : ℕ) (h : 0 < D) (l : L.length ≤ q)
    (F : ℕ → ℕ → ℚ) (G : ℕ → ℕ → ℕ)
    (agree : ∀ a t, a+t ≤ L.length → F a t = (G a t:ℚ)/s) :
    schedule (L.map (fraction D)) F 0 0 =
      (amount q D (base L) (packed L q) G:ℚ) / (D:ℚ)^q / s := by
  let H := fun a t => if a+t ≤ q then (G a t:ℚ)/s else 0
  rw [sameSchedule _ F H 0 0 (by
    intro a t ht
    simp only [List.length_map,add_zero] at ht
    exact (agree a t ht).trans (if_pos (ht.trans l)).symm),series L q D h l]
  simp only [amount,dot,Nat.cast_sum,sum_div,H]
  apply sum_congr rfl
  intro i _
  generalize i%(q+1)=a
  generalize i/(q+1)=t
  split
  · rename_i ht
    by_cases zero : s=0
    · simp [zero]
    have y : (D:ℚ)^q = (D:ℚ)^(q-(a+t))*D^(a+t) := by rw [←pow_add,Nat.sub_add_cancel ht]
    rw [y]
    push_cast
    field_simp
  simp

#print axioms scheduleNat
end Packed
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
