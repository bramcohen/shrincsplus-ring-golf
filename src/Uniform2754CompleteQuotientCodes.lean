import Uniform2754CompleteQuotientBins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000

namespace Coins.Account.CarrierEncode

variable {n s : ℕ} {k : Fin 3}
namespace OwnerCode

/-- All possible quotient codes for a prescribed set of target owners.
Each helper contributes exactly 4, 2, or 1 quotient choices. -/
def copies (k : Fin 3) := 64 / Event.width k

theorem copiesBound (k : Fin 3) : copies k ≤ 64 := Nat.div_le_self ..

theorem quotientLt (k : Fin 3) (v : Owner) :
    v.val / Event.width k < copies k := by
  have h := v.isLt
  fin_cases k <;> norm_num [copies,Event.width] <;> omega

def tuple (k : Fin 3) (p : Owner × (Fin n → Fin (copies k))) : Fin (n+1) → Owner :=
  Fin.cons p.1 fun i => Fin.castLE (copiesBound k) (p.2 i)

theorem tupleInj (k : Fin 3) : Function.Injective (tuple (n:=n) k) := by
  intro p q h
  refine Prod.ext ?_ (funext fun i => Fin.ext ?_)
  · simpa [tuple] using congrFun h 0
  simpa [tuple] using congrArg Fin.val (congrFun h i.succ)

def codes (k : Fin 3) (A : Finset Owner) (D : Finset (DrawRanks n)) :
    Finset (PrefixCode n) := ((A ×ˢ univ).image (tuple k)) ×ˢ D

theorem codesCard (k : Fin 3) (A : Finset Owner) (D : Finset (DrawRanks n)) :
    (codes k A D).card = A.card * copies k ^ n * D.card := by
  rw [codes,card_product,card_image_of_injective _ (tupleInj k),card_product,card_univ,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem codesMem {z : Bucket n × Ticket} {A : Finset Owner} {D : Finset (DrawRanks n)}
    {u : DrawRanks n} (k : Fin 3) (h : z.2.1.1 ∈ A) (m : u ∈ D) :
    (quotients k z,u) ∈ codes k A D := by
  refine mem_product.mpr ⟨mem_image.mpr ⟨(z.2.1.1,fun i =>
    ⟨_,quotientLt k (z.1 i).1.1⟩),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩,m⟩

#print axioms codesCard
#print axioms codesMem

end OwnerCode

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
