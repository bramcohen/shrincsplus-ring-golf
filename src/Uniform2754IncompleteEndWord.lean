import Alias29PinHalfRoutes
import Uniform2754IncompleteGuard
import Alias29PinLast
import Alias29PinEndUnique

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.EndWord
open Finset Contacts
open _root_.Uniform2754.IncompleteWord
open _root_.Uniform2754.IncompleteEndFold
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

variable {a w : Path} {i j : ℕ}

theorem onlyArrival (hi : i < 8) (hj : j < 8)
    (e : (slot a w 36 i).arrival = true) (f : (slot a w 36 j).arrival = true) : i=j :=
  endUnique (by omega) (by omega)
    (usedAlias _ _ ((arrivalEq ..).mp e)) (usedAlias _ _ ((arrivalEq ..).mp f))

theorem paidCenter (h : a.site 36 = w.site 36) (hi : i < 8) :
    (slot a w 36 i).arrival = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  exact noCenterAlias h (by omega : i ≤ 9) (usedAlias _ _ ((arrivalEq ..).mp e))

theorem outerUnique (e : outerAt a w 36 i) (f : outerAt a w 36 j) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (separate e f l).elim
  · exact l
  exact (separate f e l).elim

theorem outerQuiet (e : outerAt a w 36 i) (hi : i < 8) :
    Models a w 36 .dark ∧ Models a w 40 .dark := by
  refine ⟨⟨trivial,fun n h => lastSilent e hi n (by omega)⟩,trivial,?_⟩
  intro n h
  have t := lastSilent e hi (4+n) (by omega)
  rw [show 36+(4+n)=40+n by omega] at t
  exact t

/-- The comparison mask m belongs to one rank word. A visit or departure
always covers its digit and a send or follow reads the corresponding bit. -/
def fails (e : Event) (bad : Bool) : Bool :=
  match e with
  | .visit | .depart => false
  | .send | .follow => bad
  | .silent | .enter => true

def failed (f : ℕ → Event) (m : ℕ) :=
  ∑ j ∈ range 4, if fails (f j) (m.testBit j) then 2^j else 0

def tableMask (r : Run) (m : ℕ) :=
  match r with
  | .dark => 15
  | .initial d => liveMask 0 d m
  | .joins j d => liveMask (j+1) d m
  | .visit j => 15 ^^^ 2^j
  | .send j => sendMask j m

theorem runMasks (r : Run) (h : r.valid) {m : ℕ} (hm : m < 16) :
    failed r.atSlot m = tableMask r m := by
  have test : ∀ m : Fin 16,
      failed Run.dark.atSlot m.val = tableMask .dark m.val ∧
      (∀ d : Fin 5, failed (Run.initial d).atSlot m = tableMask (.initial d) m) ∧
      (∀ j : Fin 4, failed (Run.visit j).atSlot m = tableMask (.visit j) m ∧
        failed (Run.send j).atSlot m = tableMask (.send j) m ∧
        ∀ d : Fin 5, j.val < d.val → failed (Run.joins j d).atSlot m = tableMask (.joins j d) m) := by
    decide +kernel
  obtain ⟨a,b,c⟩ := test ⟨m,hm⟩
  cases r with
  | dark => exact a
  | initial d => exact b ⟨d,Nat.lt_succ_of_le h⟩
  | joins j d => exact (c ⟨j,lt_of_lt_of_le h.1 h.2⟩).2.2 ⟨d,Nat.lt_succ_of_le h.2⟩ h.1
  | visit j => exact (c ⟨j,h⟩).1
  | send j => exact (c ⟨j,h⟩).2.1

theorem physical (a w : Path) (s m : ℕ) (hm : m < 16) :
    ∃ r, Models a w s r ∧ failed (slot a w s) m = tableMask r m ∧
      ((r.atSlot 3).live = true ↔ a.site (s+4)=w.site (s+4)) := by
  obtain ⟨r,h⟩ := classify a w s
  refine ⟨r,h,?_,?_⟩
  · rw [←runMasks r h.1 hm]
    exact sum_congr rfl fun j hj => by rw [h.2 j (mem_range.mp hj)]
  rw [←h.2 3 (by decide),carry,sameCenter]

open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

/-- The half-cone route for a missed ordinary digit uses only silent
owners. Multiple witnesses all pay from at least the following date. -/
theorem repairRoute {H : Type} (p : Tapes H) (w : Path) (i : ℕ) (hi : i < 8)
    (join : Joined p (8-i+1) (36+i+1) (Sibling w (36+i)))
    (missing : ¬Visited p (36+i+1) (Sibling w (36+i))) :
    ∃ xs : List (Mark H), xs.map forget ∈ lastRoutes (8-i) xs.length ∧
      ∀ m ∈ xs, (if 1 < xs.length then 1 else 0) ≤ m.i ∧
        outerAt ⟨p.pos m.key,p.dir m.key,p.follows m.key⟩ w 36 i := by
  obtain ⟨xs,e⟩ := halfExists (f:=frame w (36+i)) join missing
  refine ⟨xs,lastList e,?_⟩
  intro m hm
  obtain ⟨depth,mark,edge⟩ := halfSmall e hm
  have := size_pos m.i
  refine ⟨?_,m.i,by omega,by omega,m.x,by omega,mark⟩
  by_cases z : m.i=0
  · have := (halfOrigin e hm z).1
    rw [if_neg (by omega)]
    exact Nat.zero_le _
  split <;> omega

#print axioms repairRoute
#print axioms physical
#print axioms outerQuiet
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.EndWord

namespace Uniform2754.IncompleteEndFold
open Finset IncompleteWord
noncomputable section
set_option maxHeartbeats 1600000

/-- The same marked convolution on ordered labels before taking the
quotient by the number of orderings. -/
def ordered (p : ℕ → ℚ≥0) (fee : ℚ≥0) (L0 L1 : Law) (k : ℕ) : ℕ → MDist
  | 0 => fun M I R => if R = 0 then start p fee 0 k M I else 0
  | n+1 => mpush L0 L1 1 (ordered p fee L0 L1 k n)

theorem orderPush (L : Law) (src : Dist) (n M I : ℕ) :
    ((n+1).factorial : ℚ≥0) * push L 0 (n+1 : ℚ≥0)⁻¹ src M I =
      push L 0 1 (fun m i => n.factorial * src m i) M I := by
  unfold push
  simp only [mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun h _ => sum_congr rfl fun b _ => ?_
  split
  · rw [Nat.factorial_succ]
    apply NNRat.coe_injective
    push_cast
    field_simp
  exact mul_zero _

theorem orderings (p : ℕ → ℚ≥0) (fee : ℚ≥0) (L0 L1 : Law) (k n M I R : ℕ) :
    (n.factorial : ℚ≥0) * endDist p fee L0 L1 k n M I R =
      ordered p fee L0 L1 k n M I R := by
  induction n generalizing M I R with
  | zero => simp [ordered,endDist]
  | succ n ih =>
    rw [endDist,ordered,mpush,mpush,mul_add]
    congr 1
    · rw [orderPush]
      simp_rw [ih]
    split
    · rw [orderPush]
      simp_rw [ih]
    exact mul_zero _

/-- A physical split of the degree between ordinary first uses, repairs,
and the next word contributes exactly one summand in the word kernel. -/
theorem wordTerm (B : WordBlock) (F : BlockFold.Vec End ℚ≥0)
    (k n m i h r u v z : ℕ) (mask : m < 16) (fit : k+n ≤ B.cap)
    (live : i ≤ k+n) (guard : B.guard = true → u+k+n ≤ B.cap) :
    B.table k n m i r * repair B.rho B.price B.cap B.b m h v * F ⟨i,u,z⟩ ≤
      wordKernel B F ⟨k,n+h+u,r+v+z⟩ := by
  unfold wordKernel
  dsimp only
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (a:=m) (mem_range.mpr mask))
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (a:=n) (mem_range.mpr (by omega)))
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (a:=i) (mem_range.mpr (by omega)))
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (a:=h) (mem_range.mpr (by omega)))
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (a:=r) (mem_range.mpr (by omega)))
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (a:=v) (mem_range.mpr (by omega)))
  rw [show n+h+u-n-h=u by omega,show r+v+z-r-v=z by omega,
    if_pos ⟨by omega,by omega,by omega,guard⟩]

#print axioms orderings
#print axioms wordTerm
end
end Uniform2754.IncompleteEndFold
