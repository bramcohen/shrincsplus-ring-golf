import Uniform2754OutsideTripleMajorMenu
import Uniform2754OutsideTripleMajorOther
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
open Finset Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000

def middle (b : Fin 17) := 1 ≤ b.val ∧ b.val ≤ 15
def start (b : Fin 17) : ℤ := if b.val=1 then 0 else 64*(b.val:ℤ)-32
def width (b : Fin 17) : ℕ := if b.val=1 ∨ b.val=15 then 96 else 64
def edgeSlot (b : Fin 17) : Fin 17 :=
  if b.val=1 then 0 else if b.val=15 then 16 else b

theorem limits {b : Fin 17} (m : middle b) :
    0 ≤ start b ∧ start b + width b ≤ 1024 := by
  unfold middle at m
  unfold start width
  split_ifs <;> omega

/-- A marker reaches at most two adjacent zones. -/
theorem adjacent {i : ℕ} {x : ℤ} {b c : Fin 17} (lo : 4 ≤ i) (hi : i<10)
    (mb : middle b) (mc : middle c) (par : b.val%2=c.val%2)
    (hb : touches 10 (width b) (start b) i x) (hc : touches 10 (width c) (start c) i x) :
    b=c := by
  have h := size_mono (show 10-i-1 ≤ 5 by omega)
  change size _ ≤ 32 at h
  have w : (2*x+1)*size (10-i-1) = (2*x-1)*size (10-i-1)+2*size (10-i-1) := by ring
  unfold touches at hb hc
  rw [w] at hb hc
  unfold middle at mb mc
  unfold width start at hb hc
  apply Fin.ext
  split_ifs at hb hc <;> omega

theorem internal {i : ℕ} {x z : ℤ} {c b : Fin 17} (mb : middle b)
    (h : touches 10 32 (grid16.start c) i x) (lo : 4 ≤ i) (hi : i < 10)
    (l : start b ≤ z) (u : z < start b + width b)
    (e : FrameOf.covers i x 10 z) : c=b ∨ c=edgeSlot b := by
  rw [start16] at h
  unfold middle at mb
  unfold start at l u; unfold width at u
  unfold edgeSlot
  have separate : (c.val=0 ∧ z<48) ∨ (c.val=16 ∧ 976≤z) ∨
      (64*(c.val:ℤ)-32 ≤ z ∧ z < 64*c.val+32) := by
    interval_cases i <;> norm_num [FrameOf.covers,touches,size] at e h <;>
      split_ifs at h <;> omega
  split_ifs at l u ⊢ <;> omega

def spanSet (i : ℕ) (x : ℤ) := Ico (max 0 ((2*x-1)*size (10-i-1)))
    (min 1024 ((2*x+1)*size (10-i-1)))

theorem span_mem {i : ℕ} {x z : ℤ} (l : 0 ≤ z) (u : z < 1024)
    (e : FrameOf.covers i x 10 z) : z ∈ spanSet i x :=
  mem_Ico.mpr ⟨max_le l e.1, lt_min u e.2⟩

theorem span_cost {i : ℕ} {x : ℤ} {b : Fin 17} (lo : 4 ≤ i) (hi : i < 10)
    (h : touches 10 32 (grid16.start b) i x) (bad : ¬(i=4 ∧ x=b.val)) :
    (spanSet i x).card ≤ 32 := by
  unfold spanSet
  rw [Int.card_Ico]
  rw [start16] at h
  interval_cases i <;> norm_num [size,touches] at h ⊢ <;> split_ifs at h <;> omega

theorem edge_cost {i : ℕ} {x : ℤ} {b : Fin 17} (lo : 4 ≤ i) (hi : i < 10)
    (h : touches 10 32 (grid16.start b) i x) (edge : b.val=0 ∨ b.val=16) :
    (spanSet i x).card ≤ 32 := by
  by_cases e : i=4 ∧ x=b.val
  · rcases e with ⟨rfl,rfl⟩
    unfold spanSet
    rw [Int.card_Ico]
    norm_num [size]
    omega
  exact span_cost lo hi h e

#print axioms internal
#print axioms adjacent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
