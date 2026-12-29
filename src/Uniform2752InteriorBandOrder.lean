import Alias29Geometry
import Mathlib

/-! Reordering ordinary requests within a four-date block. A moved
request cannot supply the same label as a contact it crosses. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option autoImplicit false

theorem reach_same {x x' y : ℤ} {d : ℕ} (r : reaches x d y) (h : same x x') :
    reaches x' d y := by
  obtain ⟨w,lo,hi,hw⟩ := r
  refine ⟨w,lo,hi,?_⟩
  exact ((Int.ModEq.refl (n := 2049) (size d)).mul
    (show Int.ModEq 2049 x' x from h.symm) |>.add (Int.ModEq.refl w)).trans hw

/-- Within nine turns the successor lift is in [-256,767]. -/
theorem no_edge {x y : ℤ} {n : ℕ} (lag : n + 1 ≤ 9)
    (source : alt 0 (size (9-(n+1))) x) (dest : alt 0 512 y) :
    ¬ reaches x (n+1) y := by
  intro r
  obtain ⟨a,lo,hi,eq⟩ := source
  obtain ⟨z,zlo,zhi,zy⟩ := lift (reach_same r eq.symm)
  have m := size_mono (show n ≤ 8 by omega)
  change size n ≤ 256 at m
  have pos := size_pos n
  have bound := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * size n by omega)
  rw [← size_succ, ← size_add, show n + 1 + (9-(n+1)) = 9 by omega] at bound
  change 2 ^ (n+1) * a ≤ (512 : ℤ) at bound
  rw [pow_succ, mul_comm (2^n : ℤ) 2] at bound
  have nonneg := Int.mul_nonneg (show 0 ≤ 2 * size n by omega) lo
  change 2 * size n * a ≤ 512 at bound
  exact altExclusion zy (by omega) (by omega) dest

/-- Exits in the same frame lift into [-512,1023]. -/
theorem no_exit {x y : ℤ} {d : ℕ} (lag : d ≤ 9)
    (source : -1 ≤ x ∧ x ≤ 0) (dest : alt 0 512 y) :
    ¬ reaches x d y := by
  rintro ⟨w,lo,hi,hw⟩
  have m := size_mono lag
  change size d ≤ 512 at m
  have pos := size_pos d
  have l := Int.mul_le_mul_of_nonneg_left source.1 (show 0 ≤ size d by omega)
  have u := Int.mul_le_mul_of_nonneg_left source.2 (show 0 ≤ size d by omega)
  rw [mul_neg,mul_one] at l
  rw [mul_zero] at u
  exact altExclusion hw (by omega) (by omega) dest

structure Record (Λ : Type) where
  label : Λ
  date : ℕ
  slot : Option ℕ

variable {Λ : Type} [DecidableEq Λ]

/-- A slot is present only on D, O and X records. -/
def moved (j a : ℕ) (x : Record Λ) : Bool :=
  match x.slot with
  | none => false
  | some t => decide (j < t ∧ a ≤ t ∧ t < a+4 ∧ a ≤ x.date ∧ x.date < a+4)

def reorder (j a : ℕ) (xs : List (Record Λ)) :=
  xs.filter (fun x => !(moved j a x)) ++ xs.filter (moved j a)

theorem prescriptions {j a : ℕ} {xs : List (Record Λ)}
    (cross : xs.Pairwise (fun x y => moved j a x → ¬ moved j a y → x.label ≠ y.label))
    (l : Λ) :
    (reorder j a xs).filter (fun x => x.label == l) = xs.filter (fun x => x.label == l) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨front,rest⟩ := List.pairwise_cons.mp cross
    specialize ih rest
    unfold reorder at *
    by_cases move : moved j a x
    · by_cases lab : x.label = l
      · have empty : (xs.filter (fun y => !(moved j a y))).filter
            (fun y => y.label == l) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          obtain ⟨mem,flag⟩ := List.mem_filter.mp hy
          have ne := front y mem move (by simpa using flag)
          simpa [← lab] using Ne.symm ne
        simp only [List.filter_append,empty,List.nil_append] at ih
        simp [move,lab,List.filter_append,empty,ih]
      · simp [move,lab,List.filter_append] at ih ⊢
        exact ih
    · simp [move,List.filter_append] at ih ⊢
      by_cases lab : x.label = l <;> simp [lab, ih]

structure Tape (Λ : Type) where
  pos : Λ → ℕ → Fin 2049
  dir : Λ → ℕ → Bool
  follows : ∀ l t, pos l (t+1) =
    ⟨(2*(pos l t).val+(dir l t).toNat)%2049, Nat.mod_lt _ (by decide)⟩

/-- A common frame for an earlier alternate and a later site.
The coordinates may be reflected and may wrap around zero. -/
def Framed (tape : Tape Λ) (x y : Record Λ) : Prop :=
  ∃ (left : Bool) (origin : ℤ) (i : ℕ),
    alt 0 (size (9-(y.date-x.date))) (orient left origin (tape.pos x.label x.date).val i) ∧
    alt 0 512 (orient left origin (tape.pos y.label y.date).val (i + (y.date-x.date)))

omit [DecidableEq Λ] in
theorem Framed.distinct {tape : Tape Λ} {x y : Record Λ}
    (frame : Framed tape x y) (early : x.date < y.date) (close : y.date ≤ x.date + 9) :
    x.label ≠ y.label := by
  intro eq
  obtain ⟨left,origin,i,src,dst⟩ := frame
  have h := orientReach left origin i (tapeReach (tape.pos x.label) (tape.dir x.label)
    (tape.follows x.label) x.date (y.date-x.date))
  rw [show x.date + (y.date-x.date) = y.date by omega] at h
  rw [← eq] at dst
  cases e : y.date - x.date with
  | zero => omega
  | succ n =>
    rw [e] at h src dst
    exact no_edge (by omega) src dst h

/-- For chronologically ordered blocks the only crossings are ties
or later contacts inside the same four dates. -/
theorem block_order {tape : Tape Λ} {j a : ℕ} {xs : List (Record Λ)}
    (block : ∀ x ∈ xs, a ≤ x.date ∧ x.date < a+4)
    (chrono : xs.Pairwise fun x y => x.date ≤ y.date)
    (tie : xs.Pairwise fun x y => x.date = y.date → x.label ≠ y.label)
    (frame : ∀ x ∈ xs, ∀ y ∈ xs, moved j a x → ¬ moved j a y →
      x.date < y.date → Framed tape x y)
    (l : Λ) :
    (reorder j a xs).filter (fun x => x.label == l) = xs.filter (fun x => x.label == l) := by
  apply prescriptions
  clear l
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨ord,rest⟩ := List.pairwise_cons.mp chrono
    obtain ⟨different,tail⟩ := List.pairwise_cons.mp tie
    refine List.pairwise_cons.mpr ⟨?_,ih (fun y hy => block y (by simp [hy])) rest tail ?_⟩
    · intro y hy mx my
      rcases (ord y hy).eq_or_lt with eq|lt
      · exact different y hy eq
      · have bx := block x (by simp)
        have by' := block y (by simp [hy])
        exact (frame x (by simp) y (by simp [hy]) mx my lt).distinct lt (by omega)
    · exact fun y hy z hz => frame y (by simp [hy]) z (by simp [hz])

#print axioms block_order
#print axioms no_edge
#print axioms no_exit
#print axioms prescriptions
end Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
