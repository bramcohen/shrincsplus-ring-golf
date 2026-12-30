import Uniform2752RetainedPrefixIntervals

/-! A visit can be checked directly on a single record, with a
common direction function prescribed by the request. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {I L : Type} {u : ℕ} (hw : u ≤ 2049)

def Interval.witness (a : Interval) (p : Path) (dir : ℕ → Bool) : Prop :=
  (p.site a.start).val = a.src ∧ (p.site a.finish).val = a.dst ∧
  ∀ t, a.start ≤ t → t < a.finish → p.dir t = dir t

theorem observe_of_witness (a : Interval) (D : Finset I) (tape : I → L → Tape45 u)
    (pick : I → L) (dir : ℕ → Bool) (times : a.start ≤ a.finish) (stop : a.finish ≤ 45)
    (read : ∀ i ∈ D, a.witness (walk45 hw (tape i (pick i))) dir)
    (l : L) (F : Finset (Tape45 u))
    (src : ∀ y ∈ F, ∃ j ∈ D, pick j = l ∧ tape j l = y) :
    a.observes hw F := by
  have ok (y) (hy : y ∈ F) : a.witness (walk45 hw y) dir := by
    obtain ⟨j,hj,rfl,rfl⟩ := src y hy
    exact read j hj
  refine ⟨times,stop,fun y hy => (ok y hy).1,?_,fun y hy => (ok y hy).2.1⟩
  intro y hy v hv t ht hu
  exact ((ok y hy).2.2 t ht hu).trans ((ok v hv).2.2 t ht hu).symm

def atPoint (n z : ℕ) : Interval := ⟨n,z,n,z,false⟩

theorem point_witness (p : Path) (n z : ℕ) (dir : ℕ → Bool)
    (hit : (p.site n).val = z) : (atPoint n z).witness p dir :=
  ⟨hit,hit,fun _ h h' => (not_lt_of_ge h h').elim⟩

#print axioms observe_of_witness
#print axioms point_witness
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
