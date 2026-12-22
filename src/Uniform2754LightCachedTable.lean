import Uniform2754LightFittedStrip
import Uniform2754LightTagCache

/-! UNTESTED. Reuse the cached fifth row in the tail and root fits.
The certificate for each saved field only reads earlier stages. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightPriceDigits Uniform2754.LightLiveFit

variable (q : Nat) (i : Fin 3) (d : Nat → JointStrip) (c : TagCache)

def testTag (m n : Nat) :=
  savedTag c m (stageRow (fixedWidth i) q (d 0).last (d 0).base
    (fun b k => (d k).counts b) (fun b k => (d k).lanes b) c m) n

def tableFromTags (tag : Nat → Nat → Nat) : LiveTable :=
  let u := fixedWidth i
  let base := (d 0).base
  let T := fun b k => (d k).counts b
  let K := fun b k => (d k).lanes b
  let prev := autoStock base (tag 4) 2
  { tags := tag
    slots := fitSlots u q base prev T K
    extra := fitExtra u q base prev T K
    hits := fitHits u q base prev T K }

def cachedTable : LiveTable :=
  tableFromTags q i d (cachedTag (fixedWidth i) q (d 0).last (d 0).base
    (fun b k => (d k).counts b) (fun b k => (d k).lanes b) c)

theorem cachedTable_eq (ok : ∀ m < 5, ∀ n < 384, testTag q i d c m n = true) :
    cachedTable q i d c = fitTable q i d := by
  unfold cachedTable
  rw [cachedTag_eq (fixedWidth i) q (d 0).last (d 0).base
    (fun b k => (d k).counts b) (fun b k => (d k).lanes b) c ok] <;> rfl

#print axioms cachedTable_eq
end Uniform2754.LightNumericBill
