import Uniform2752InteriorJointBlockNames
import Uniform2752InteriorJointStableDates

/-! JointCompulsorySplit2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
variable {k : Fin 3} {q : ℕ}
open Bands.Arrival.DatedOrders

theorem removedIff (d : Recipe k q) (s : Fin 44) (l : Fin q) :
    l ∈ d.removeAt s ↔ d.raw.compulsoryArr = some (s,l) := by
  unfold Recipe.removeAt
  cases d.raw.compulsoryArr with
  | none => simp
  | some p =>
    rcases p with ⟨t,i⟩
    by_cases e : t = s <;> simp [e,eq_comm]

theorem placedArrival (a : Bucket q) (r : Ticket) (L : Placement q)
    (h : shared k a r L) (s : Fin 44) (i : Fin q) (eq : L.forced = some (s,i)) :
    i ∈ arrive k a r s.val := by
  rcases h with ⟨rfl,_⟩ | ⟨x,l,_,_,_,branches⟩
  · simp [plain] at eq
  rcases branches with ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,t,_,rfl⟩
  · simp [plain] at eq
  try simp only at eq
  split at eq
  · have pair : (t,l) = (s,i) := Option.some.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
  · contradiction

theorem removedSubset {J : Type} (k : Fin 3) (f : J ↪ Fin q) (a : Bucket q)
    (r : Ticket) (tag : Pins J) (lo : 4 ≤ q) (hi : q ≤ 28) (menu : Finset Arc → ℕ) :
    let Y := putCols k f (a,r) tag
    let S := fromTickets k q lo hi menu
    S.family.E Y.1 Y.2 → ∀ s : Fin 44, (S.get Y.1 Y.2).removeAt s ⊆ arrive k a r s.val := by
  intro Y S ev s l hl
  rw [← arrivePins k f a r tag s.val s.isLt]
  exact placedArrival Y.1 Y.2 (placement k Y.1 Y.2) (placed ev.1) s l
    ((removedIff _ _ _).mp hl)

def slot44 (b : Fin 11) (i : Fin 4) : Fin 44 := ⟨4*b.val+i.val,by omega⟩

theorem removedUnique (d : Recipe k q) (b : Fin 11) :
    Subsingleton (Tagged fun i => d.removeAt (slot44 b i)) := by
  constructor
  rintro ⟨i,⟨l,hl⟩⟩ ⟨j,⟨m,hm⟩⟩
  have e := Option.some.inj (((removedIff d _ _).mp hl).symm.trans
    ((removedIff d _ _).mp hm))
  obtain ⟨t,rfl⟩ := Prod.mk.inj e
  have eq : i = j := Fin.ext (Nat.add_left_cancel (congrArg Fin.val t))
  subst j
  rfl

#print axioms removedIff
#print axioms placedArrival
#print axioms removedSubset
#print axioms removedUnique
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
