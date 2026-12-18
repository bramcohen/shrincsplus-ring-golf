import Uniform2754HighSourceOrbitEvent
import Uniform2754HighSourceOrbitSort
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ}
structure Owners (P : Prefix s f k t) (lag : ℕ) where
  labels : Bands
  plans : Fin 3 → Plan t
  legal : ∀ i,scheduled P lag (labels i) (plans i).stop
  future : (Fin 3 → Option Trace) → Prop

variable {P : Prefix s f k t} (o : Owners P lag)

def Owners.holds (x : Bucket 3) :=
  (∀ i,atStop P (realSeat i) (o.plans i).stop (x i)) ∧
  o.future (fun i => shown k (o.plans i) (x i))

def Owners.test (g : Fin 6) (y : Fin 3 → Option Trace) :=
  o.future (y ∘ (shuffle g).symm)

theorem Owners.row {g : Fin 6} (e : sortedBy o.labels g) (i : Fin 3) :
    suitable P lag (layout o.labels).1 (layout o.labels).2.1 (layout o.labels).2.2
      i.val ((o.plans ∘ order g) i).stop :=
  calendar P (e i) (o.legal (order g i))

theorem Owners.book (g : Fin 6) (x : Bucket 3) (h : o.holds x) :
    booked P (o.plans ∘ order g) (o.test g) g x := by
  refine ⟨fun i => h.1 _,?_⟩
  unfold test
  let y := fun i => shown k (o.plans i) (x i)
  change o.future ((y ∘ (shuffle g)) ∘ (shuffle g).symm)
  rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  exact h.2

theorem sortedOrbit {B : Bands} {g h : Fin 6} (a : sortedBy B g)
    (m : h ∈ orbit (layout B) g) : sortedBy B h := by
  intro i
  rw [←bandEq g h m i,←a,slotEq]

theorem Owners.payment (c : Choices s f k t lag (layout o.labels)) (x : Bucket 3)
    (r : ℚ) (hit : o.holds x)
    (menus : ∀ g,sortedBy o.labels g → ∃ a : Fin c.count,
      r ≤ c.w a ∧ c.P=P ∧ c.L a=o.plans ∘ order g ∧ ∀ y,o.test g y → c.A a y) :
    r ≤ payout c x := by
  obtain ⟨he,g,hg⟩ := arrange o.labels
  apply (le_div_iff₀ (by exact_mod_cast copiesPos (layout o.labels) :
    (0:ℚ)<copies (layout o.labels))).mpr
  rw [mul_comm]
  apply supports c he
  right
  refine ⟨g,?_⟩
  intro h m
  obtain ⟨a,l,p,b,z⟩ := menus h (sortedOrbit hg m)
  refine ⟨a,l,?_⟩
  rw [p,b]
  have q := o.book h x hit
  exact ⟨q.1,z _ q.2⟩
#print axioms Owners.payment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
