import Uniform2752LargeFirstBuild
import Uniform2752LargeFirstLaw

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Paths Batch SweepMatrix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000

structure Slots where
  law : Law
  cost : Fin 4 → ℚ
  free : Fin 4 → ℚ
  force : Fin 4 → ℚ
  cost0 : ∀ i, 0 ≤ cost i
  free0 : ∀ i, 0 ≤ free i
  force0 : ∀ i, 0 ≤ force i

namespace Slots

def pass (j : ℕ) (z : Fin 11) (D : Miss) (i h : FirstState) :=
  (∀ a : Fin 4, 4*z.val+a.val = j → a ∈ D) ∧
  h.2.val = (2*i.2.val + (decide (∃ a ∈ D, j < 4*z.val+a.val ∧ 4*z.val+a.val ≤ 35)).toNat) % 8

def weight (s : Slots) (D : Miss) := ∏ a ∈ D, s.cost a

def freeWeight (s : Slots) (D : Miss) :=
  ∑ a : Fin 4, s.free a * s.weight (D.erase a)

theorem weight0 (s : Slots) (D : Miss) : 0 ≤ s.weight D :=
  prod_nonneg fun a _ => s.cost0 a

theorem freeWeight0 (s : Slots) (D : Miss) : 0 ≤ s.freeWeight D :=
  sum_nonneg fun a _ => mul_nonneg (s.free0 a) (s.weight0 _)

def ordinary (s : Slots) (j : ℕ) (z : Fin 11) : Entry where
  pay i h m := ∑ D : Miss, if pass j z D i h then
    s.law.pay none i h m D * s.weight D else 0
  pos i h m := sum_nonneg fun D _ => by
    split
    · exact mul_nonneg (s.law.nonneg ..) (s.weight0 D)
    · exact le_rfl

def modified (s : Slots) (j : ℕ) (z : Fin 11) : Entry where
  pay i h m := ∑ D : Miss, if pass j z D i h then
    s.law.pay none i h m D * s.freeWeight D +
    ∑ a ∈ s.law.support, s.force a * (s.law.pay (some a) i h m D * s.weight D)
    else 0
  pos i h m := sum_nonneg fun D _ => by
    split
    · exact add_nonneg (mul_nonneg (s.law.nonneg ..) (s.freeWeight0 D))
        (sum_nonneg fun a _ => mul_nonneg (s.force0 a) (mul_nonneg (s.law.nonneg ..) (s.weight0 D)))
    · exact le_rfl

theorem force_free (s : Slots) (j : ℕ) (z : Fin 11) (i h : FirstState) :
    (s.modified j z).pay i h 0 = ∑ D : Miss, if pass j z D i h then
      s.law.pay none i h 0 D * s.freeWeight D else 0 := by
  simp [modified,Law.force_zero]

end Slots

def rawMask (no : ℕ → Prop) (z : Fin 11) : Miss :=
  univ.filter fun a => no (4*z.val+a.val)

theorem mask_pass (no : ℕ → Prop) (j : ℕ) (miss : no j) (z : Fin 11)
    (i h : FirstState) (act : ℕ → Bool)
    (eq : ∀ t, act t = decide (∃ a : Fin 4, j < 4*t+a.val ∧ 4*t+a.val ≤ 35 ∧ no (4*t+a.val)))
    (step : h.2.val = (2*i.2.val + (act z.val).toNat) % 8) :
    Slots.pass j z (rawMask no z) i h := by
  refine ⟨fun a ha => mem_filter.mpr ⟨mem_univ _,ha.symm ▸ miss⟩,?_⟩
  have test : act z.val = decide (∃ a ∈ rawMask no z,
      j < 4*z.val+a.val ∧ 4*z.val+a.val ≤ 35) := by
    rw [eq]
    simp [rawMask,and_comm,and_left_comm,and_assoc]
  rw [← test]
  exact step

theorem physical_mask {q : ℕ} {k : Fin 3} {a : Bucket q} {r : Ticket} {j : ℕ}
    (hit : prefixOK k j a r) (z : Fin 11) :
    Slots.pass j z (rawMask (unpaid k a r) z)
      ((tapeRecord k a r j).state z.castSucc) ((tapeRecord k a r j).state z.succ) :=
  mask_pass _ _ (first_unpaid hit) z _ _ (activity k a r j) (fun _ => rfl)
    (record_flags (boundaryCount k a r) (arrivals11 (MiddleBand.physical k q) a r)
      (activity k a r j) z)

def inputsOf (j : ℕ) (slots : Fin 11 → Slots) (normal : ℚ) (hn : 0 ≤ normal)
    (guard : Bool → Fin 34 → ℚ) : Inputs where
  x z := (slots z).ordinary j z
  y z := (slots z).modified j z
  normal := normal
  nonneg := hn
  guard := guard

#print axioms physical_mask
#print axioms Slots.force_free
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
