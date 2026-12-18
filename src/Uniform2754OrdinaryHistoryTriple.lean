import Uniform2754OrdinaryHistoryOther
import Uniform2754OrdinaryGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

variable {H : Type} {f : FrameOf} {p : Tapes H} {t : ℕ}
    {a b c : Mark H}

def tripleCalendar (a b c : Mark H) :=
  a.x = 0 ∧ b.i = 1 ∧ b.x = 1 ∧ c.x = size c.i ∧
    ((a.i = 0 ∧ c.i = 1) ∨ (a.i = 1 ∧ c.i = 0) ∨ (a.i = 1 ∧ c.i = 1))

theorem tripleTake {l r : ℤ} {xs : List (Mark H)}
    (h : (profile f p t 11).Trail 0 (size 11) l r (a::xs)) :
    f.marker p t a.i a.x a.key ∧ Cover.L 11 a.i a.x ≤ r ∧
    r < R 11 a.i a.x ∧ l < Cover.L 11 a.i a.x ∧
    (profile f p t 11).Trail 0 (size 11) (r+0) (R 11 a.i a.x) xs := by
  cases h with
  | take u v h => exact ⟨u.1.2,by simpa [profile] using u.2.1,u.2.2,v,h⟩

theorem threeSites (h : Complete f p t 11 [a,b,c]) : tripleCalendar a b c := by
  have low (x : Mark H) (hx : x ∈ [a,b,c]) : x.i=0 ∨ x.i=1 := by
    have l := levels h le_rfl x hx
    simp only [List.length_cons,List.length_nil] at l
    omega
  have ha := low a (by simp)
  have hb := low b (by simp)
  have hc := low c (by simp)
  obtain ⟨ma,l,_,_,h⟩ := tripleTake h
  obtain ⟨_,_,_,lb,h⟩ := tripleTake h
  obtain ⟨mc,_,v,lc,h⟩ := tripleTake h
  have e : R 11 c.i c.x = size 11 := by
    generalize eq : R 11 c.i c.x = u at h
    cases h
    rfl
  have aa : 0 ≤ a.x := ma.1
  have cc : c.x ≤ size c.i := mc.2.1
  unfold tripleCalendar
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;>
    simp only [Cover.L,R,ha,hb,hc,show 11-1-1=9 by decide,show 11-0-1=10 by decide,
      show size 10=1024 by decide,show size 9=512 by decide,show size 11=2048 by decide,
      show size 0=1 by decide,show size 1=2 by decide] at e l v lb lc aa cc ⊢ <;> try simp
  all_goals omega

def threePrice (j : ℕ) : Occurrence := fun k n a r =>
  fullAt j k n a r ∧ ∃ x y z, tripleCalendar x y z ∧
    (firstFrame k r j).marker (Event.tapes k a) (j+1) x.i x.x x.key ∧
    (firstFrame k r j).marker (Event.tapes k a) (j+1) y.i y.x y.key ∧
    (firstFrame k r j).marker (Event.tapes k a) (j+1) z.i z.x z.key ∧
    x.key ≠ y.key ∧ x.key ≠ z.key ∧ y.key ≠ z.key

theorem triplePhysical {j : ℕ} {k : Fin 3} {n : ℕ} {a : Bucket n} {r : Ticket}
    (h : shape j 3 k n a r) : threePrice j k n a r := by
  obtain ⟨u,xs,t,l⟩ := h
  obtain _|⟨x,_|⟨y,_|⟨z,_|⟨v,vs⟩⟩⟩⟩ := xs <;> simp at l
  have key := Cover.distinct t le_rfl (by simp)
  have allowed := Band.Trail.after _ t
  refine ⟨u,x,y,z,threeSites t,(allowed x (by simp)).1.2,(allowed y (by simp)).1.2,
    (allowed z (by simp)).1.2,?_,?_,?_⟩
  · exact fun e => (by decide : (0 : Fin 3) ≠ 1) (key e)
  · exact fun e => (by decide : (0 : Fin 3) ≠ 2) (key e)
  exact fun e => (by decide : (1 : Fin 3) ≠ 2) (key e)

#print axioms triplePhysical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
