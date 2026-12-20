import Uniform2754CarrierFifthBill

/-! Each label stores the input exponent relative to the day-20
binary scale. Recover the shift scale from the checked product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
open Finset _root_.Uniform2754.CarrierPacked
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

structure Label (n : ℕ) where
  part : Part n
  lo : ℕ
  hi : ℕ
  exponent : ℕ

variable {n : ℕ}

def Label.segment (l : Label n) : Segment n :=
  let c := (2:ℚ)^l.exponent / 2^144
  ⟨l.part,l.lo,l.hi,c,(l.part.scale : ℚ) * (33/32) / 2^384 / c⟩

def Label.valid (l : Label n) :=
  decide (min l.hi (n-1-l.part.i) ≤ l.part.N)

theorem Label.ready (l : Label n) (ok : l.valid = true) : l.segment.Ready := by
  have pos : (2:ℚ)^l.exponent / 2^144 ≠ 0 := by positivity
  refine ⟨?_,?_,of_decide_eq_true ok⟩
  · dsimp [segment]
    positivity
  · dsimp [segment]
    rw [mul_comm,div_mul_cancel₀ _ pos]

def Label.key (l : Label n) : Key := (l.part.i,l.lo,l.hi)

def checked (ls : List (Label n)) :=
  ls.all Label.valid && decide (ls.map Label.key = keys n)

def Project (ls : List (Label n)) (v : List ℕ) :=
  ∀ (S : Step) (T : Table) (Z : Finset Census) (q : ℕ), q < n →
    (∀ z, z ∈ Z ↔ z.load=q) → good T →
    (∀ l ∈ ls, l.segment.Incoming T) → (∀ l ∈ ls, l.segment.Covered S T) →
      (∑ z ∈ Z, Rolling.roll S T z / (z.centers.factorial : ℚ)) ≤
        (v[q]?.getD 0 : ℕ) / (2:ℚ)^107

theorem certified {ls : List (Label n)} {v : List ℕ} {ps : List (Part n)}
    (ok : checked ls = true) (parts : ls.map Label.part = ps)
    (margin : ∀ q < n, 33 * (ps.map fun p => p.cost q).sum ≤ 32 * (v[q]?.getD 0 * 2^277)) :
    Project ls v := by
  intro S T Z q hq slice nn inp pay
  rw [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine paid S T Z q (ls.map Label.segment) ?_ hq slice nn ?_ ?_ ?_ v ?_
  · rw [List.map_map]
    exact ok.2
  · intro s hs
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
    exact l.ready (List.all_eq_true.mp ok.1 l hl)
  · intro s hs
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
    exact inp l hl
  · intro s hs
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
    exact pay l hl
  · rw [List.map_map]
    rw [← parts] at margin
    simpa only [List.map_map,Function.comp_def,Label.segment] using margin q hq

#print axioms certified
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
