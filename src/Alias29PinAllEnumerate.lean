import Alias29PinAllLegs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
set_option maxHeartbeats 16000000
set_option maxRecDepth 22000
def offered8 (c : Bool) (z : Pick8) :=
  z.2.1.valid8 ∧ (z.2.1.atSlot 0).central=c ∧
  (z.1=true → c=false) ∧ (z.2.1.toll=1 → z.1=true) ∧
  (z.2.2=true → (z.2.1.atSlot 7).live=true ∨ (z.2.1=.dark ∧ z.1=true))
def can8 (c : Bool) (z : Pick8) : Bool :=
  let v := match z.2.1 with
    | .dark => true
    | .initial j => decide (j ≤ 8)
    | .joins i j => decide (i < j ∧ j ≤ 8)
    | .visit i | .send i => decide (i < 8)
  v && decide ((z.2.1.atSlot 0).central=c ∧
    (z.1=true → c=false) ∧ (z.2.1.toll=1 → z.1=true) ∧
    (z.2.2=true → (z.2.1.atSlot 7).live=true ∨ (z.2.1=.dark ∧ z.1=true)))
theorem canIff (c : Bool) (z : Pick8) : can8 c z=true ↔ offered8 c z := by
  rcases z with ⟨u,r,s⟩
  cases r <;> simp only [can8,Bool.and_eq_true,decide_eq_true_eq,offered8,Run.valid8]
def menuCheck8 (c : Bool) := (univ ×ˢ (runList8 ×ˢ univ)).filter (fun z => can8 c z=true)
theorem menuCount8 : ∀ c : Bool,(menuCheck8 c).card=(legs8 c).length := by decide +kernel
theorem menuPass8 : ∀ c : Bool,∀ z ∈ legs8 c,can8 c (combine8 z)=true := by decide +kernel
theorem choicesEq8 (g : Status) :
    ((legs8 g.live).map combine8).toFinset = choices8 g := by
  have e : choices8 g = menuCheck8 g.live := by
    ext z
    simp only [choices8,menuCheck8,mem_filter,canIff]
    rfl
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have h : legal8 g (combine8 l) := (canIff ..).mp (menuPass8 _ _ hl)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨listed8 h.1,mem_univ _⟩⟩,h⟩
  rw [e,menuCount8,List.toFinset_card_of_nodup (legsUnique _),List.length_map]
#print axioms choicesEq8

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
