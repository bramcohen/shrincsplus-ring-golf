import Alias29ContactsPairStartCheck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

def liftTag (n t : ℕ) :=
  if 4 ≤ n then 2 else if 2 ≤ n then max 1 t else t
def promote (w : Window) : Window :=
  {w with tx := liftTag w.x w.tx, ty := liftTag w.y w.ty, tz := liftTag w.z w.tz}
def classCode (a t : ℕ) :=
  if a = 0 then 0 else if a = 1 then t+1 else if a = 2 then t+3 else if a = 3 then t+5 else 8
def classSize (j : ℕ) :=
  if j = 0 then 0 else if j ≤ 3 then 1 else if j ≤ 5 then 2 else if j ≤ 7 then 3 else 4
def classTag (j : ℕ) :=
  if j ≤ 3 then j-1 else if j ≤ 5 then j-3 else if j ≤ 7 then j-5 else 2

theorem promoteClass {a t : ℕ} (h : within a t) :
    let j := classCode a (liftTag a t)
    j<9 ∧ classSize j = a ∧ classTag j = liftTag a t := by
  rcases h with ⟨ha,ht,e⟩
  interval_cases a <;> interval_cases t <;> first | decide | exact (by have := e rfl;omega)

theorem classLift {n t : ℕ} (h : within n t) :
    within n (liftTag n t) ∧ budget t ≤ budget (liftTag n t) := by
  rcases h with ⟨ha,ht,e⟩
  unfold within; interval_cases n <;> interval_cases t <;> first | decide | exact (by have := e rfl;omega)

theorem Fits.promoteFits {q b : ℕ} {g : Fin q → Status} {w : Window}
    (h : Fits b g w) : Fits b g (promote w) := by
  have x := classLift h.capX
  have y := classLift h.capY
  have z := classLift h.capZ
  exact ⟨h.reach,h.k,h.x,h.y,h.z,fun t r => (h.tx t r).trans x.2,fun t r => (h.ty t r).trans y.2,
    fun t r => (h.tz t r).trans z.2,x.1,y.1,z.1,h.size⟩

theorem promote_twice (w : Window) : promote (promote w) = promote w := by
  have l (n t : ℕ) : liftTag n (liftTag n t) = liftTag n t := by
    unfold liftTag;split_ifs <;> omega
  simp [promote,l]

def recent (b : ℕ) (w : Window) : Prop :=
  (b=0 → w.x=0) ∧ (b≤1 → w.y=0) ∧ (b≤2 → w.z=0)
theorem recent_next {b q a i t : ℕ} {w : Window} (h : recent b w) :
    recent (b+1) (promote (advanceWindow w q a i t)) := by
  simp only [recent,promote,advanceWindow]
  rcases h with ⟨x,y,z⟩
  omega
#print axioms Fits.promoteFits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
