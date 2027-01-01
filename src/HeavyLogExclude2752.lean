import HeavyLogActual2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Log
variable {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]

variable {I : Type} (J : Finset I) (names : I → Fin n → L)
  (deny : Fin n → I → Finset L)

def excluded (i : Fin n) (s : State n L) : Finset L :=
  univ.filter fun l => ∃ p ∈ J, pre i.val (names p) = s ∧ l ∈ deny i p

theorem earlier_eq {f g : Fin n → L} {i : Fin n} (eq : pre i.val f = pre i.val g)
    {w : Fin n} (lt : w < i) : f w = g w := by
  have e := congrFun eq w
  simp only [pre,if_pos (show w.val < i.val from lt),Option.some.injEq] at e
  exact e

structure Deductions (d : Fin n → ℕ) : Prop where
  local_eq : ∀ i, ∀ p ∈ J, ∀ w ∈ J, pre i.val (names p) = pre i.val (names w) →
    deny i p = deny i w
  allowed : ∀ i, ∀ p ∈ J, names p i ∉ deny i p
  count : ∀ i, ∀ p ∈ J, d i ≤ (deny i p).card

variable {d : Fin n → ℕ} (h : Deductions J names deny d)
include h in
theorem exact_set (i : Fin n) (p : I) (hp : p ∈ J) :
    excluded J names deny i (pre i.val (names p)) = deny i p := by
  ext l
  rw [excluded,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨w,hw,eq,hl⟩
    rw [← h.local_eq i w hw p hp eq]
    exact hl
  exact fun hl => ⟨p,hp,rfl,hl⟩

include h in
theorem fits (i : Fin n) (f : Fin n → L) (hf : f ∈ J.image names) :
    f i ∉ excluded J names deny i (pre i.val f) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hf
  rw [exact_set J names deny h i p hp]
  exact h.allowed i p hp

include h in
theorem size (i : Fin n) (f : Fin n → L) (hf : f ∈ J.image names) :
    d i ≤ (excluded J names deny i (pre i.val f)).card := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hf
  rw [exact_set J names deny h i p hp]
  exact h.count i p hp
end Log

#print axioms Log.earlier_eq
#print axioms Log.exact_set
#print axioms Log.fits
#print axioms Log.size
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
