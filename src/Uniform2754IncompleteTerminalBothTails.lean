import Uniform2754IncompleteTerminalPhysicalTails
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {x y : Fin n → Choice} {T : Finset (Fin n)} {w e : Shape n}
local instance : DecidableEq Role := Classical.typeDecidableEq _

def bothHeads (bs : List Bool) (x y : Fin n → Choice) (i : Fin n) :=
  if (x i).1 = .dark then lastHeads 36 bs y i
  else if survives (x i).1 then combined bs (x i).1 (y i).1
  else runHead 36 bs 36 (x i).1

def bothLengths (x y : Fin n → Choice) (i : Fin n) :=
  if (x i).1 = .dark then lastLengths y i
  else if survives (x i).1 then lastLengths y i
  else 46-endPos 36 (x i).1

theorem tails36 (eq : e.1 = readBits r 36 (46-36)) (a : modelsAt k r b s 36 x)
    (d : modelsAt k r b s 40 y) (cs : ∀ i ∈ s, contact k 36 r (b i) (e.2 i))
    (sub : T ⊆ liveSet (active s y) y)
    (two : ∀ j ∈ T, (w.2 j).bits = readBits (b j) 44 2) :
    hasTails (active s x ∪ added s y false) T w (bothHeads e.1 x y) (bothLengths x y) e := by
  intro i hi
  rw [bothHeads,bothLengths]
  rcases mem_union.mp hi with m | m
  · obtain ⟨h,used⟩ := mem_filter.mp m
    rw [if_neg used,if_neg used]
    by_cases live : survives (x i).1 = true
    · rw [if_pos live,if_pos live,combinedRole eq (cs i h) (a i h) (d i h) live]
      exact lastTail _ sub two d
    have out : i ∉ T := by
      intro ht
      have ymem := (mem_filter.mp (sub ht)).1
      have no : i ∉ prior s y false := by
        rw [priorEq a d]
        exact fun z => live (mem_filter.mp z).2
      exact disjoint_left.mp (addedDisjoint a d) (mem_filter.mpr ⟨h,used⟩)
        (mem_sdiff.mpr ⟨ymem,no⟩)
    rw [if_neg live,if_neg live,guardTail,if_neg out,
      contactHead le_rfl le_rfl (by decide) eq (cs i h) (a i h) used (fun _ => rfl)]
    exact exMem ..
  obtain ⟨z,no⟩ := mem_sdiff.mp m
  obtain ⟨h,used⟩ := mem_filter.mp z
  have dark : (x i).1 = .dark := by
    by_contra ne
    exact disjoint_left.mp (addedDisjoint a d) (mem_filter.mpr ⟨h,ne⟩) m
  have paid : starts (y i).1 = true → 40 = 36 :=
    fun start => (no (mem_filter.mpr ⟨h,rfl,start⟩)).elim
  rw [if_pos dark,if_pos dark,
    contactHead le_rfl (by decide) (by decide) eq (cs i h) (d i h) used paid]
  exact lastTail _ sub two d

#print axioms tails36
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
