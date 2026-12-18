import Uniform2754HighSourceOrbitOwners
import Uniform2754HighSourceCanonical
import Alias29ContactsPairAverage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {n : ℕ} (hn : 3 ≤ n)

def refill (b : Bucket n) (x : Bucket 3) : Bucket n :=
  fun i => if h : i.val < 3 then x ⟨i.val,h⟩ else b i

def takeThree (b : Bucket n) : Bucket 3 := fun i => b (Fin.castLE hn i)
theorem refillAt (b : Bucket n) (x : Bucket 3) (i : Fin 3) :
    refill b x (Fin.castLE hn i)=x i := by simp [refill]

def replaceThree : Equiv.Perm (Bucket n × Bucket 3) where
  toFun w := (refill w.1 w.2,takeThree hn w.1)
  invFun w := (refill w.1 w.2,takeThree hn w.1)
  left_inv := by
    rintro ⟨b,x⟩
    refine Prod.ext ?_ (funext (refillAt hn b x))
    funext i
    by_cases h : i.val<3 <;> simp [refill,takeThree,h]
  right_inv := by
    rintro ⟨b,x⟩
    refine Prod.ext ?_ (funext (refillAt hn b x))
    funext i
    by_cases h : i.val<3 <;> simp [refill,takeThree,h]

include hn in
theorem drawAverage (A : Bucket n → Prop) :
    probability A = avg (fun b : Bucket n => probability (fun x : Bucket 3 => A (refill b x))) := by
  let v : Bucket n × Bucket 3 → ℚ := fun z => Masks.ind (A z.1)
  have e : avg v = avg (fun z => v (replaceThree hn z)) := by
    unfold avg
    rw [Equiv.sum_comp]
  rw [avgProd,avgProd] at e
  simp only [v,avgConst] at e
  exact e
#print axioms drawAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
