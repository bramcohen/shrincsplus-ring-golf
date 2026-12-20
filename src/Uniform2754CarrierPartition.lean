import Uniform2754CarrierShiftBill
import Uniform2754CarrierPlan

/-! Assign each source to the grid selected by its center count and
demand. A single equality of key lists checks the entire partition. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.ShiftFiber
open Finset _root_.Uniform2754.CarrierPacked
noncomputable section
set_option exponentiation.threshold 512
variable {n : ℕ}

def assign (S : Step) (q : ℕ) (u : Part n) :=
  S.source.filter fun p => p.load ≤ q ∧ partKey u = key n p.centers (p.b+p.c+p.d)

theorem assigned (S : Step) (q : ℕ) (u : Part n) : assign S q u ⊆ S.source :=
  filter_subset _ _

theorem shape (S : Step) (q : ℕ) (hq : q < n) (u : Part n) (p : Census)
    (hp : p ∈ assign S q u) :
    p.centers=u.i ∧ p.load ≤ q ∧ p.b+p.c+p.d ≤ u.N := by
  obtain ⟨_,hl,he⟩ := mem_filter.mp hp
  have h : p.centers + (p.b+p.c+p.d) < n := by unfold Census.load at hl; omega
  have e : u.N = (key n p.centers (p.b+p.c+p.d)).2 := congrArg Prod.snd he
  exact ⟨(congrArg Prod.fst he).symm,hl,e.symm ▸ key_ge h⟩

theorem cover_eq (S : Step) (q : ℕ) (ps : List (Part n)) (p : Census) (hp : p ∈ S.source) :
    count (assign S q) p ps =
      if p.load ≤ q then ((ps.map partKey).count (key n p.centers (p.b+p.c+p.d)) : ℚ) else 0 := by
  induction ps with
  | nil => simp [count]
  | cons u ps ih =>
    unfold count at *
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.count_cons]
    simp only [assign,mem_filter,hp,true_and,beq_iff_eq,Nat.cast_add]
    by_cases hd : p.load ≤ q
    · by_cases he : partKey u = key n p.centers (p.b+p.c+p.d) <;> simp [hd,he,add_comm]
    · simp [hd]

theorem covers (S : Step) (q : ℕ) (hq : q < n) (ps : List (Part n))
    (layout : ps.map partKey = plan n) (p : Census) (hp : p ∈ S.source) :
    count (assign S q) p ps = if p.load ≤ q then 1 else 0 := by
  rw [cover_eq S q ps p hp,layout]
  split
  · rename_i h
    have e : p.centers + (p.b+p.c+p.d) < n := by unfold Census.load at h; omega
    rw [key_once e,Nat.cast_one]
  · rfl

theorem partition_paid (S : Step) (Z : Finset Census) (T : Table)
    (q : ℕ) (hq : q < n) (ps : List (Part n)) (layout : ps.map partKey = plan n)
    (slice : ∀ z, z ∈ Z ↔ z.load=q)
    (localBound : ∀ u ∈ ps, u.i ≤ q → bill S (assign S q u) Z T ≤ (u.cost q : ℚ) / 2^384)
    (v : List ℕ) (checked : (ps.map fun u => u.cost q).sum ≤ v[q]?.getD 0 * 2^277) :
    (∑ z ∈ Z, Rolling.roll S T z / (z.centers.factorial : ℚ)) ≤
      (v[q]?.getD 0 : ℕ) / (2:ℚ)^107 := by
  apply paid S Z T q (assign S q) ps (fun u _ => assigned S q u)
    (covers S q hq ps layout) slice _ v checked
  intro u hu
  by_cases hi : u.i ≤ q
  · exact localBound u hu hi
  have empty : assign S q u = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨hc,hl,_⟩ := shape S q hq u p hp
    unfold Census.load at hl
    omega
  simp [bill,empty,Part.cost,hi]

#print axioms partition_paid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.ShiftFiber
