import Alias29PinAllEnumerate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
theorem rowSame8 {r v : Run} {s : ℕ} (h : ∀ i : Fin 4,r.atSlot (s+i.val)=v.atSlot (s+i.val))
    (B : Finset (Fin 8)) (b : Fin 11) (x : Rank8 b) :
    rowTest8 r B b s x = rowTest8 v B b s x := by
  unfold rowTest8
  apply congrArg avg
  funext y
  apply congrArg Masks.ind
  apply propext
  have e (i : Fin 8) (l : s ≤ i.val) (u : i.val<s+4) : r.atSlot i.val = v.atSlot i.val := by
    simpa only [Nat.add_sub_of_le l] using h ⟨i.val-s,by omega⟩
  constructor <;> intro z i hi l u
  · simpa only [e i l u] using! z i hi l u
  simpa only [e i l u] using! z i hi l u
def halfBits8 (r : Run) : ℚ := 1 / 2^(min r.finalBit8 4-min r.first8 4)
def lastTest8 (r : Run) (B : Finset (Fin 8)) (x : Rank8 10) :=
  avg fun y => Masks.ind (∀ i ∈ B, 4 ≤ i.val → i.val < 8 →
    let t := 36+i.val
    let d := digitAt 10 x t
    ¬ d < (r.atSlot (i.val-4)).bid d (digitAt 10 y t))
theorem tailSame8 {r v : Run} (h : ∀ i : Fin 4,r.atSlot (4+i.val)=v.atSlot i.val)
    (B : Finset (Fin 8)) (x : Rank8 10) :
    rowTest8 r B 10 4 x = lastTest8 v B x := by
  unfold rowTest8 lastTest8
  apply congrArg avg
  funext y
  apply congrArg Masks.ind
  apply propext
  have e (i : Fin 8) (l : 4 ≤ i.val) : r.atSlot i.val = v.atSlot (i.val-4) := by
    simpa only [Nat.add_sub_of_le l] using h ⟨i.val-4,by omega⟩
  constructor <;> intro z i hi l u
  · simpa only [e i l] using! z i hi l u
  simpa only [e i l] using! z i hi l u
theorem halfEq8 {z : Leg8} (ok : compatible8 z) :
    bits8 (combine8 z).2.1 = halfBits8 z.2.1 * halfBits8 z.2.2.1 := by
  rw [bits8,ok.1,pow_add,halfBits8,halfBits8,one_div,one_div,one_div,mul_inv]
#print axioms tailSame8

def exponent8 (z : Leg8) : Degree8 :=
  if z.2.2.2 then if z.2.2.1=.dark then (0,0,1) else (0,1,0)
  else if z.1 ∧ z.2.1=.dark ∧ z.2.2.1=.dark then (1,0,0) else 0
def degreeFast8 (z : Pick8) : Degree8 :=
  (if z.1=true ∧ z.2.1=.dark ∧ ¬ z.2.2=true then 1 else 0,
   if z.2.2=true ∧ (z.2.1.atSlot 7).live=true then 1 else 0,
   if z.2.2=true ∧ ¬ (z.2.1.atSlot 7).live=true then 1 else 0)
theorem exponentEq8 : ∀ c : Bool, ∀ z ∈ legs8 c,degreeFast8 (combine8 z)=exponent8 z := by
  decide +kernel
def legSeries8 (c : Bool) (p : ℚ) (f g : Run → ℚ) : Series8 :=
  ((legs8 c).map (fun z => AddMonoidAlgebra.single (exponent8 z)
    ((if z.1 then p else 1) * f z.2.1 * g z.2.2.1))).sum
def firstFee8 (B : Finset (Fin 8)) (a : Rank8 9) (r : Run) :=
  halfBits8 r * rowTest8 r B 9 0 a
def secondFee8 (B : Finset (Fin 8)) (b : Rank8 10) (r : Run) :=
  halfBits8 r * lastTest8 r B b
theorem legEq8 (g : Status) (B : Finset (Fin 8)) (a : Rank8 9) (b : Rank8 10) :
    kernel8 g B a b = legSeries8 g.live (density g) (firstFee8 B a) (secondFee8 B b) := by
  rw [kernel8,←choicesEq8,List.sum_toFinset _ (legsUnique _),List.map_map,legSeries8]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have ok := legsOk _ _ hz
  have d : deg8 (combine8 z)=exponent8 z := exponentEq8 _ _ hz
  have e : ∀ i : Fin 4,(combine8 z).2.1.atSlot (0+i.val)=z.2.1.atSlot (0+i.val) :=
    fun i => by simpa using (ok.2 i).1
  simp only [Function.comp_apply,d,halfEq8 ok,rowSame8 e B 9 a,
    tailSame8 (fun i => (ok.2 i).2) B b,firstFee8,secondFee8]
  congr 1
  change _ * (if z.1 then density g else 1) * _ = _
  ring
#print axioms legEq8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
