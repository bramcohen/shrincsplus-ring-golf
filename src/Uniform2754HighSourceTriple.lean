import Uniform2754HighSourceCones
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) (n : ℕ) (x : Ticket) (i : ℕ)

def suffix (b : Bucket n) := (∀ t, i<t → t<44 → Event.valid k b x t) ∧
   Guard (Event.terminal k ∘ b) (Event.terminal k x)

def suffixRule : Rule (suffix k n x i) :=
  ((Rule.every (Ioo i 44).toList _ (validRule k n x)).both (guardRule k n x)).applyIff
    (by intro b;simp [suffix])

def occupied (z : Cover.Tile) (y : Ticket) :=
  (firstFrame k x i).atSite z.1 ((Event.path k y).site (i+1+z.1)) (1024+z.2)

def routeRule (r : List Cover.Tile) : Rule (fun b : Bucket n =>
    ∀ z ∈ r, ∃ a, occupied k x i z (b a)) :=
  Rule.every r (fun z b => ∃ a, occupied k x i z (b a))
    (fun z => request n (occupied k x i z))

def triplePresent (b : Bucket n) := ∃ r ∈ Cover.triples, ∀ z ∈ r, ∃ a, occupied k x i z (b a)

def threeRule : Rule (triplePresent k n x i) :=
  (Rule.every Cover.triples
    (fun r b => ¬∀ z ∈ r, ∃ a, occupied k x i z (b a))
    (fun r => (routeRule k n x i r).flip)).flip.applyIff
    (by intro b;simp only [triplePresent];push Not;rfl)

def threeJoined (b : Bucket n) :=
  First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i ∧
  triplePresent k n x i b ∧ suffix k n x i b

def joinedThreeRule (hi : i<44) : Rule (threeJoined k n x i) :=
  (firstRule k n x i hi).both ((threeRule k n x i).both (suffixRule k n x i))

def selectedThree (i h : ℕ) (hh : h≤11) : Occurrence :=
  fun k n b x => whole i h k n b x ∧ (selected k n i h hh x b).length=3

theorem tripleNecessary (b : Bucket n) {h : ℕ} (hh : h≤11) (lo : 2≤h)
    (e : selectedThree i h hh k n b x) : threeJoined k n x i b := by
  refine ⟨e.1.1.2,?_,fun t _ l => e.1.1.1.1 t l,e.1.1.1.2⟩
  have len := e.2
  rw [selected,dif_pos e.1] at len
  obtain ⟨w,_,g⟩ := (physicalShapes k n i h x b e.1 hh).choose_spec
  refine ⟨_,Cover.triple w hh lo len,?_⟩
  intro z m
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp m
  exact ⟨q.key,g q mem⟩

theorem tripleBound (hi : i<44) {h : ℕ} (hh : h≤11) (lo : 2≤h) :
    occurrenceCost (selectedThree i h hh) k n ≤
      Load.unitCap k * avg (fun y => priceBoxes (joinedThreeRule k n y i hi).yes) := by
  rw [targetCost]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro y
  exact (probMono (fun b e => tripleNecessary k n y i b hh lo e)).trans_eq
    (joinedThreeRule k n y i hi).pass.total
#print axioms tripleBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
