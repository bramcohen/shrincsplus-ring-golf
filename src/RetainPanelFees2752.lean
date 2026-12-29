import RetainCards2752
import RetainShortMenu2752
import RetainColdProfiles62752

namespace RetainPacked2752.ColdClip
open PriceCache RetainBatch2752
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 4000000

/-- A substitute may answer requests outside its stored panel using the original tariff. -/
structure Rates (fee : Tariff) where
  read : Tariff
  ok : read = fee

namespace Rates
variable {fee : Tariff}

def branch (test : Fin 4 → Nat → Nat → Nat → Bool) (l r : Rates fee) : Rates fee where
  read d m r' b := if test d m r' b then l.read d m r' b else r.read d m r' b
  ok := by simp only [l.ok, r.ok, ite_self]

abbrev Point := Nat × Nat × Nat × Nat × Nat

def price (fee : Tariff) (d : Fin 4) (m r b : Nat) : Point → Nat
  | (s,p,y,h,D) => fee d m r b s p y h D

def panel (d : Fin 4) (m r b M : Nat)
    (z : ∀ s p y h D, D < M → fee d m r b s p y h D = 0)
    (xs : Batch Point) (valid : Valid (price fee d m r b) xs) : Rates fee where
  read := fun d' m' r' b' s p y h D =>
    if d'=d ∧ m'=m ∧ r'=r ∧ b'=b then
      if D < M then 0 else PriceCache.lookup (price fee d m r b) (s,p,y,h,D) xs
    else fee d' m' r' b' s p y h D
  ok := by
    funext d' m' r' b' s p y h D
    split
    · rename_i hit
      rcases hit with ⟨rfl,rfl,rfl,rfl⟩
      split
      · exact (z _ _ _ _ _ (by assumption)).symm
      · exact PriceCache.lookup_eq _ _ _ valid
    · rfl

theorem quoted (rates : Rates fee) (u k E L : Nat) (i f : Bool) (x tx : Nat)
    (ys : Batch Selection.Key) (zs : Batch ColdJoin.Key)
    (sel : Selection.entries u 6 k E L i f = ys)
    (computed : combine rates.read (k+E+L) x tx ys = zs) :
    charges u fee (k,E,L,i,f,x,tx) = zs := by
  rw [rates.ok] at computed
  rw [charges, sel]
  exact computed

end Rates
end RetainPacked2752.ColdClip
