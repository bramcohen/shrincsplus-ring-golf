import Uniform2754IncompleteGuardPool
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
namespace GuardTile
variable {s : Finset (Fin n)} {e : Shape n}

theorem frontierOk {B : ℕ} {v : Role} (m : v ∈ frontier B) : allowed B v := by
  unfold frontier at m
  exact (mem_filter.mp m).2

theorem admissible {B : ℕ} (m : e ∈ inventory B s) :
    e.1.length = 46-B ∧ (∀ i ∈ s, allowed B (e.2 i)) ∧ ∀ i ∉ s, e.2 i = ⟨0,0,[]⟩ := by
  obtain ⟨a,h⟩ := mem_product.mp m
  have v := Fintype.mem_piFinset.mp h
  refine ⟨?_,?_,?_⟩
  · obtain ⟨f,_,eq⟩ := mem_image.mp a
    rw [←eq,List.length_ofFn]
  · intro i hi
    have z := v i
    rw [if_pos hi] at z
    exact frontierOk (v:=e.2 i) (B:=B) z
  intro i hi
  have z := v i
  rwa [if_neg hi,mem_singleton] at z

def choicesAt (v : Role) : Finset Bool := if v.lag = 0 then {false} else univ

def branches (s : Finset (Fin n)) (e : Shape n) :=
  Fintype.piFinset (fun i : s => choicesAt (e.2 i.val))

def expanded (s : Finset (Fin n)) := (inventory 44 s).sigma (fun e => branches s e)

def encode (s : Finset (Fin n)) (z : Σ _ : Shape n, s → Bool) : Bits × (s → Tile) :=
  ((start z.1.1).2, fun i => tile (z.1.2 i.val) (z.2 i))

theorem readBack {bs : List Bool} (len : bs.length = 2) :
    [(start bs).2.1,(start bs).2.2] = bs := by
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
  rfl

theorem recover {b : s → Bool} (he : e ∈ inventory 44 s) (hb : b ∈ branches s e) (i : s) :
    decode ((encode s ⟨e,b⟩).2 i) = (e.2 i.val,b i) := by
  apply decodeTile ((admissible he).2.1 i i.property)
  intro h
  have q := Fintype.mem_piFinset.mp hb i
  rwa [choicesAt,if_pos h,mem_singleton] at q

theorem inject (s : Finset (Fin n)) : Set.InjOn (encode s) (expanded s) := by
  rintro ⟨e,b⟩ he ⟨v,c⟩ hv eq
  obtain ⟨m,a⟩ := mem_sigma.mp he
  obtain ⟨p,d⟩ := mem_sigma.mp hv
  have h (i : s) : (e.2 i.val,b i) = (v.2 i.val,c i) := by
    rw [←recover m a,←recover p d,eq]
  have ec : e = v := by
    apply Prod.ext
    · rw [←readBack (admissible m).1,←readBack (admissible p).1]
      exact congrArg (fun z : Bits × (s → Tile) => [z.1.1,z.1.2]) eq
    funext i
    by_cases u : i ∈ s
    · exact congrArg Prod.fst (h ⟨i,u⟩)
    exact ((admissible m).2.2 i u).trans ((admissible p).2.2 i u).symm
  have bc : b = c := funext fun i => congrArg Prod.snd (h i)
  rw [ec,bc]

theorem payExpansion (s : Finset (Fin n)) :
    ∑ e ∈ inventory 44 s, ∑ b ∈ branches s e, bill (encode s ⟨e,b⟩) ≤ pool (↥s) := by
  rw [←poolBill,sum_sigma' (σ:=fun _ : Shape n => s → Bool)]
  change (∑ x ∈ expanded s, bill (encode s x)) ≤ _
  rw [←sum_image (f:=bill) (inject s)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => billNN y)

#print axioms payExpansion
end GuardTile
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
