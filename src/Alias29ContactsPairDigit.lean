import Alias29ContactsPairDuty
import Alias29ContactsBind
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

variable {H : Type} (p : H → Path) (w : Path) (b : ℕ)
def hitDigit (r : H → Choice) (z : H → Fin (radix b)) (a : Fin (radix b)) (i : Fin 4) :=
  ∃ j, vec b a i < offerAt b ((r j).run.atom 1) (z j) i

def matchesMask (mask : Mask) (r : H → Choice) (z : H → Fin (radix b)) (a : Fin (radix b)) :=
  ∀ i : Fin 4, hitDigit b r z a i ↔ i ∉ mask

def digitMask (mask : Mask) (z : H → Fin (radix b)) (a : Fin (radix b)) :=
  ∀ i : Fin 4, Direct (paths p) w (fun j => digitAt b (z j)) (digitAt b a) (4*b+i.val) ↔ i ∉ mask

theorem oneDigit {r : H → Choice} (m : ∀ j, Choice.Matches (p j) w (4*b) (r j))
    (z : H → Fin (radix b)) (a : Fin (radix b)) (i : Fin 4) :
    Direct (paths p) w (fun j => digitAt b (z j)) (digitAt b a) (4*b+i.val) ↔
    hitDigit b r z a i := by
  let d : H → Fin (radix b) → Draw := fun j t => ⟨p j,digitAt b t⟩
  have k (j : H) :
      offer d w (4*b) (fun _ => cap b) j (z j) = offerAt b ((r j).run.atom 1) (z j) :=
    (modelDirect d w b j (z j) 1 ((r j).run) (z j) (m j).1 (fun _ => rfl)).2
  have h := Paths.bounded b a (4*b+i.val)
  simp only [hitDigit,←k,offer,d,vec,Direct,GoodSend,Visited,paths]
  constructor
  · rintro (⟨j,t⟩|⟨j,t,e⟩)
    · exact ⟨j,by rw [if_pos t];omega⟩
    exact ⟨j,by split <;> omega⟩
  rintro ⟨j,e⟩
  split at e
  · exact Or.inl ⟨j,by assumption⟩
  split at e
  · exact Or.inr ⟨j,by assumption,by omega⟩
  omega

theorem allDigits {r : H → Choice} (m : ∀ j, Choice.Matches (p j) w (4*b) (r j))
    (mask : Mask) (z : H → Fin (radix b)) (a : Fin (radix b)) :
    digitMask p w b mask z a ↔ matchesMask b mask r z a := by
  simp only [digitMask,matchesMask,oneDigit p w b m]

theorem stripMask (mask : Mask) (t : Fin 11) (z : Strip H) (v : Vector11) :
    (∀ i : Fin 4, Direct (paths p) w (stripDigits z) (Paths.ordinary v) (4*t.val+i.val) ↔ i ∉ mask) ↔
      digitMask p w t.val mask (z t) (v t) := by
  rw [digitMask]
  apply forall_congr'
  intro i
  simp only [Direct,GoodSend,stripDigits,ordinaryAt _ _ t (show (4*t.val+i.val)/4=t.val by omega)]

#print axioms stripMask
#print axioms allDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
