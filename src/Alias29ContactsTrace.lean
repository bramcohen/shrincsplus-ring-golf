import Alias29ContactsGuardOnly
import Alias29ContactsCapacity
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8500
theorem intervalBits {x y : Path} {j : ℕ}
    (a : x.site j = y.site j) (b : x.site (j+11) = y.site (j+11)) :
    read x j 11 = read y j 11 := by
  apply faithful
  have e := congrArg Fin.val b
  rw [position,position,a] at e
  have h := small 11 (read x j 11)
  have g := small 11 (read y j 11)
  omega

theorem bitsAt {x y : Path} {j i : ℕ} (h : read x j 11 = read y j 11)
    (l : j ≤ i) (u : i<j+11) : x.dir i = y.dir i := by
  have r := congrFun h ⟨i-j,by omega⟩
  simpa only [read,Nat.add_sub_of_le l] using r

variable (k : Fin 3)
abbrev Waves := Site × Site × Site × Site
def flight (a : Core k) : Fin (Event.width k) × Waves :=
  let p := routeOf k a
  (a.1,p.site 11,p.site 22,p.site 33,p.site 44)
theorem flightInj : Function.Injective (flight k) := by
  intro x y h
  simp only [flight,Prod.mk.injEq] at h
  obtain ⟨a,b,c,d,e⟩ := h
  have z : (routeOf k x).site 0 = (routeOf k y).site 0 := Fin.ext (congrArg (fun z : Fin (Event.width k) => z.val) a)
  apply (canonical k).2 x y a
  intro i l
  rcases (show i<11 ∨ 11 ≤ i ∧ i<22 ∨ 22 ≤ i ∧ i<33 ∨ 33 ≤ i by omega) with q|q|q|q
  · exact bitsAt (intervalBits z b) (Nat.zero_le _) q
  · exact bitsAt (intervalBits b c) q.1 q.2
  · exact bitsAt (intervalBits c d) q.1 q.2
  exact bitsAt (intervalBits d e) q l

variable {q : ℕ} (a : Bucket q)
def checkpoint (t : ℕ) := Wave.known (Event.tapes k a) t
def admissible : Finset (Fin (Event.width k) × Waves) :=
  univ ×ˢ (checkpoint k a 11 ×ˢ (checkpoint k a 22 ×ˢ (checkpoint k a 33 ×ˢ univ)))
theorem seen {r : Ticket} (h : Event.regular k a r) (t : ℕ) (l : t≤44) :
    (Event.path k r).site t ∈ checkpoint k a t := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  exact joinedSuffix (Event.tapes k a) (Event.path k r)
    (a:=Event.last ∘ a) (b:=Event.last r) (u:=Event.digits ∘ a) (v:=Event.digits r)
    l h.2 (fun j _ hj => h.1 j hj)
theorem validTrace {r : Ticket} (h : Event.regular k a r) :
    flight k (draw k r).1 ∈ admissible k a := by
  simp only [flight,admissible,mem_product,mem_univ,true_and,and_true,drawSite k r 11 (by decide),
    drawSite k r 22 (by decide),drawSite k r 33 (by decide)]
  exact ⟨seen k a h _ (by decide),seen k a h _ (by decide),seen k a h _ (by decide)⟩
#print axioms flightInj
#print axioms validTrace
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
