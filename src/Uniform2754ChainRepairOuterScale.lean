import Uniform2754ChainRepairOuter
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


namespace Brackets

def denom : ℕ := 2^52
def top (fine : Bool) (r j : ℕ) : ℕ :=
  if r ≤ 2 then [0,4503599627370496,7800463371553963,11915404618625492,17442366354791860,25074981509728014,35746213855876475,50752990253420164,71916718841526523,101805261688510008,144044802143415293,203759889229148752].getD j 0
  else if r ≤ 4 then [0,4503599627370496,10265987132289953,19381317875801768,34326396828658036,59167203744046651,100708281835594709,170377627038122779,287385538232152406,484033532750590305,814641442571313088,1370560327598734987].getD j 0
  else if fine then [0,4503599627370496,11777168058184193,24718411594272595,48154804739483075,90886892887596967,169037380997571525,312167747277689155,574489945724002821,1055426664662318378,1937318180330850482,3554576675979297351].getD j 0
  else (2^j-1)*denom

def value (fine : Bool) (r j : ℕ) :=
  if r ≤ 8 then (top fine r j : ℚ)/denom else flat r j

theorem allowed : ∀ fine : Bool,∀ r : Fin 9, ∀ j : Fin 12,2 ≤ r.val →
    ((2:ℚ)^j.val-1)^(r.val-1)  ≤  value fine r.val j.val ^ r.val := by decide +kernel

def scale (fine : Bool) : Scale where
  V := value fine
  nn := by
    intro r j
    rw [value]
    split
    · positivity
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  gain := by
    intro r j lo _ h
    by_cases e : r ≤ 8
    · exact allowed fine ⟨r,by omega⟩ ⟨j,by omega⟩ lo
    rw [value,if_neg e]
    exact flatOk j r lo

theorem none (fine : Bool) (r : ℕ) : (scale fine).V r 0=0 := by
  change value fine r 0=0
  simp only [value,top,flat]
  split_ifs <;> simp
#print axioms scale
end Brackets
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

