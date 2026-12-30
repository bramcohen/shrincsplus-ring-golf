import Uniform2752LargeFirstReadArrival

/-! The target path, samples and names determine the survivor set
without inspecting any bits beyond the end of a read interval. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Finset Contacts Retained Ordering
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {q n c m : ℕ} {S : Miss} {f : Option (Fin 4)}
    (p : Fin q → Path) (w : Path) (s : ℕ) (x : Samples n S f c m)
    (g : Fin c → Fin q) (l : Fin m → Fin q) (a : Option (Fin q))

def centers (i : ℕ) := univ.filter fun y => liveAt (p y) w s i

def entryEnd (i : Fin c) := readEnd (window w s) 0 (x.1 i).2
def extraEnd (i : Fin m) := readEnd (window w s) (x.2.1 i).1.val.succ (x.2.1 i).2.2
def fixedEnd (i : Fin (must f)) := readEnd (window w s) (f.getD 0).succ (x.2.2 i).2

structure Lineup : Prop where
  entries : ∀ i, Reading (p (g i)) w s 0 (entryEnd (f := f) w s x i)
  extras : ∀ i, Incoming (p (l i)) w s (x.2.1 i).1.val.val (extraEnd (f := f) w s x i)
  fixed : ∀ y, a = some y → ∃ i : Fin (must f),
    Incoming (p y) w s (f.getD 0).val (fixedEnd (f := f) w s x i)
  cover : ∀ y ∈ centers p w s 4, (∃ i, g i = y) ∨ (∃ i, l i = y) ∨ a = some y

theorem lineup
    (init : univ.image g = centers p w s 0)
    (im : univ.image l = Ordering.additional (freshSet (centers p w s)) a)
    (hf : ∀ y, a = some y → y ∈ freshSet (centers p w s))
    (slot : a.map (turn (centers p w s)) = f)
    (read : recorded (f := f) (window w s) x (turn (centers p w s))
      (fun y => window (p y) s) g l (forcedWord (fun y => window (p y) s) a)) :
    Lineup (f := f) p w s x g l a := by
  obtain ⟨slots,eg,el,ef⟩ := read
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have mem : g i ∈ centers p w s 0 := init ▸ mem_image_of_mem g (mem_univ i)
    exact ⟨(mem_filter.mp mem).2,(agrees_cut _ _ _ _).mp (eg i)⟩
  · intro i
    have mem : l i ∈ freshSet (centers p w s) := by
      rw [← (Ordering.groups _ a hf).1,← im]
      exact mem_union_left _ (mem_image_of_mem l (mem_univ i))
    obtain ⟨on,off⟩ := at_turn mem
    rw [← slots i] at on off
    exact ⟨fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩),
      ⟨(mem_filter.mp on).2,(agrees_cut _ _ _ _).mp (el i)⟩⟩
  · intro y hy
    obtain ⟨on,off⟩ := at_turn (hf y hy)
    rw [hy,Option.map_some] at slot
    subst f
    let i : Fin (must (some (turn (centers p w s) y))) := ⟨0,Nat.zero_lt_one⟩
    have eq := ef rfl i
    rw [hy] at eq
    exact ⟨i,fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩),
      ⟨(mem_filter.mp on).2,(agrees_cut _ _ _ _).mp eq⟩⟩
  intro y hy
  have mem := contains (centers p w s) (le_refl 4) hy
  rw [carrier,← init,← (Ordering.groups _ a hf).1,← im] at mem
  simp only [mem_union,mem_image,mem_univ,true_and] at mem
  refine mem.imp_right (Or.imp_right fun h => ?_)
  cases a with
  | none => exact (notMem_empty _ h).elim
  | some b => exact congrArg some (mem_singleton.mp h).symm

def survivors : Finset (Fin q) :=
  univ.filter fun y =>
    (∃ i, g i = y ∧ entryEnd (f := f) w s x i = 4) ∨
    (∃ i, l i = y ∧ extraEnd (f := f) w s x i = 4) ∨
    (a = some y ∧ ∃ i, fixedEnd (f := f) w s x i = 4)

theorem Lineup.finish (h : Lineup (f := f) p w s x g l a) :
    centers p w s 4 = survivors (f := f) w s x g l a := by
  have done {y : Fin q} {a d : ℕ} (h : Reading (p y) w s a d) :
      liveAt (p y) w s 4 ↔ d = 4 := by
    rw [h.at_site (h.bits.1.trans h.bits.2.1) le_rfl]
    exact ⟨fun le => le_antisymm h.bits.2.1 le,fun e => e.ge⟩
  ext y
  constructor
  · intro hy
    have eq := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases h.cover y hy with ⟨i,rfl⟩|⟨i,rfl⟩|e
    · exact Or.inl ⟨i,rfl,(done (h.entries i)).mp eq⟩
    · exact Or.inr (Or.inl ⟨i,rfl,(done (h.extras i).run).mp eq⟩)
    obtain ⟨i,inc⟩ := h.fixed y e
    exact Or.inr (Or.inr ⟨e,i,(done inc.run).mp eq⟩)
  intro hy
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp hy).2 with ⟨i,rfl,e⟩|⟨i,rfl,e⟩|⟨e,i,hi⟩
  · exact (done (h.entries i)).mpr e
  · exact (done (h.extras i).run).mpr e
  obtain ⟨j,inc⟩ := h.fixed y e
  have one : must f ≤ 1 := by unfold must; split <;> decide
  have same : i = j := Fin.ext (by omega)
  rw [same] at hi
  exact (done inc.run).mpr hi

#print axioms lineup
#print axioms Lineup.finish
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
