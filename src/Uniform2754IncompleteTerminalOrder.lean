import Uniform2754IncompleteTerminalVariant
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable {m : ℕ} {s u : Finset (Fin n)} {J : Finset (Fin m)}

def number (s : Finset (Fin n)) : ↥s ≃ Fin s.card := Fintype.equivFinOfCardEq (by simp)

def markedNames (s u : Finset (Fin n)) :=
  (univ.filter fun i : s => i.val ∈ u).image (number s)

theorem numbered (i : s) : number s i ∈ markedNames s u ↔ i.val ∈ u := by
  simp [markedNames]

theorem markedCard (s u : Finset (Fin n)) : (markedNames s u).card = (s ∩ u).card := by
  rw [markedNames,card_image_of_injective _ (number s).injective]
  let v := univ.filter fun i : s => i.val ∈ u
  have h : v.image Subtype.val = s ∩ u := by
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_inter.mpr ⟨x.property,(mem_filter.mp hx).2⟩
    intro hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    exact mem_image.mpr ⟨⟨i,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
  exact (card_image_of_injective v Subtype.val_injective).symm.trans (congrArg Finset.card h)

abbrev Orders (s u : Finset (Fin n)) (J : Finset (Fin m)) :=
  _root_.Uniform2754.IncompleteRows.Names.Assignments J (markedNames s u)

theorem ordersCard (sz : m = s.card) (eq : J.card = (s ∩ u).card) :
    Fintype.card (Orders s u J) = (s ∩ u).card.factorial * (s.card-(s ∩ u).card).factorial := by
  unfold Orders
  rw [_root_.Uniform2754.IncompleteRows.Names.count _ _ (eq.trans (markedCard s u).symm),
    markedCard,sz,Nat.descFactorial_self]

def orderedName (a : Orders s u J) (i : Fin m) : Fin n := ((number s).symm (a.val i)).val

def named (f : Fin m → Fin n) (inj : Function.Injective f) (mem : ∀ i, f i ∈ s)
    (tag : ∀ i, f i ∈ u ↔ i ∈ J) : Orders s u J :=
  ⟨⟨fun i => number s ⟨f i,mem i⟩,fun _ _ e => inj (congrArg Subtype.val ((number s).injective e))⟩,
    fun i => (numbered (u:=u) ⟨f i,mem i⟩).trans (tag i)⟩

theorem namedEq (f : Fin m → Fin n) (inj : Function.Injective f) (mem : ∀ i, f i ∈ s)
    (tag : ∀ i, f i ∈ u ↔ i ∈ J) : orderedName (named f inj mem tag) = f := by
  funext i
  exact congrArg Subtype.val ((number s).symm_apply_apply ⟨f i,mem i⟩)

#print axioms ordersCard
#print axioms namedEq
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
