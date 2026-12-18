import Uniform2754ChainLateProofRowBid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

theorem truncatedRun (w : Run) (hw : w.valid) (c : ℕ) (_hc : c < 4)
    (off : (w.atSlot c).central = false) :
    ∃ v : Run, v.valid ∧ ∀ i, i < 4 →
      (if i < c then w.atSlot i else Reentry.Event.silent) = v.atSlot i := by
  cases w with
  | dark => exact ⟨.dark,trivial,fun i _ => by simp [Run.atSlot]⟩
  | initial d =>
    have lt : d < c := by
      simp only [Run.atSlot] at off
      split_ifs at off <;> simp [Reentry.Event.central] at off <;> omega
    refine ⟨.initial d,hw,fun i hi => ?_⟩
    split
    · rfl
    · simp [Run.atSlot,show ¬i<d by omega,show i≠d by omega]
  | joins a d =>
    by_cases early : c ≤ a
    · refine ⟨.dark,trivial,fun i hi => ?_⟩
      split
      · simp [Run.atSlot,show i<a by omega]
      · rfl
    have lt : d < c := by
      simp only [Run.atSlot] at off
      split_ifs at off <;> simp [Reentry.Event.central] at off <;> omega
    refine ⟨.joins a d,hw,fun i hi => ?_⟩
    split
    · rfl
    · simp [Run.atSlot,show ¬i<a by omega,show i≠a by omega,
        show ¬i<d by omega,show i≠d by omega]
  | visit a =>
    by_cases h : a < c
    · refine ⟨.visit a,hw,fun i hi => ?_⟩
      split
      · rfl
      · simp [Run.atSlot,show i≠a by omega]
    · refine ⟨.dark,trivial,fun i hi => ?_⟩
      split
      · simp [Run.atSlot,show i≠a by omega]
      · rfl
  | send a =>
    by_cases h : a < c
    · refine ⟨.send a,hw,fun i hi => ?_⟩
      split
      · rfl
      · simp [Run.atSlot,show i≠a by omega]
    · refine ⟨.dark,trivial,fun i hi => ?_⟩
      split
      · simp [Run.atSlot,show i≠a by omega]
      · rfl

theorem shapeAt (k : Fin 3) (x y : Ticket) (s r j : ℕ)
    (off : r < j+1 → ¬together k x y r) :
    ∃ v : Run, v.valid ∧ ∀ i, i < 4 → s+i ≤ j →
      cutEvent k x y r (s+i) = v.atSlot i := by
  by_cases before : r ≤ s
  · exact ⟨.dark,trivial,fun i _ _ => by simp [cutEvent,show ¬s+i<r by omega,Run.atSlot]⟩
  obtain ⟨w,hw,eq⟩ := Reentry.classify (Event.path k y) (Event.path k x) s
  by_cases h : r < s+4 ∧ r ≤ j
  · have d : (w.atSlot (r-s)).central = false := by
      rw [← eq _ (by omega),Bool.eq_false_iff]
      intro h'
      have e := (sameCenter _ _ _ _).mp h'
      rw [show s+(r-s)=r by omega] at e
      exact off (by omega) e
    obtain ⟨v,hv,g⟩ := truncatedRun w hw (r-s) (by omega) d
    refine ⟨v,hv,fun i hi _ => ?_⟩
    rw [← g i hi,← eq i hi,cutEvent,slot]
    split_ifs <;> first | rfl | omega
  · refine ⟨w,hw,fun i hi le => ?_⟩
    rw [cutEvent,if_pos (show s+i<r by omega)]
    exact eq i hi
#print axioms shapeAt
theorem fixedRuns (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ)
    (b : Fin 11) (j : ℕ) (hb : 4*b.val ≤ j)
    (off : ∀ i, r i < j+1 → ¬together k x (y i) (r i)) :
    ∃ q : Fin n → Choice, (∀ i, (q i).run.valid) ∧
    ∀ i : Fin 4, i.val ≤ j-4*b.val → ∀ l,
      cutEvent k x (y l) (r l) (4*b.val+i.val) = (q l).run.atSlot i.val := by
  choose v hv eq using fun l => shapeAt k x (y l) (4*b.val) (r l) j (off l)
  exact ⟨fun l => .plain (v l),hv,fun i hi l => eq l i.val i.isLt (by omega)⟩

theorem rankBound (k : Fin 3) (b : Fin 11) (hb : 4*b.val ≤ j)
    (x : Ticket) (y : Bucket n) (a : Schedule n j) (r : Fin n → ℕ)
    (off : ∀ i, r i < j+1 → ¬together k x (y i) (r i))
    (X : Row (Fin n) b → Ticket) (Y : Row (Fin n) b → Bucket n)
    (px : ∀ z, Event.path k (X z) = Event.path k x)
    (py : ∀ z l, Event.path k (Y z l) = Event.path k (y l))
    (dx : ∀ z, ∀ i : Fin 4, Event.digits (X z) (4*b.val+i.val) = vec b.val z.2 i)
    (dy : ∀ z l, ∀ i : Fin 4, Event.digits (Y z l) (4*b.val+i.val) = vec b.val (z.1 l) i) :
    ∃ q : Fin n → Choice, (∀ i, (q i).run.valid) ∧
      avg (fun z => Masks.ind (respects k (X z) (Y z) r a)) ≤
        Single.digitCost b (j-4*b.val) (doubles a b) q := by
  obtain ⟨q,v,e⟩ := fixedRuns k x y r b j hb off
  refine ⟨q,v,maskAverage k b hb a r q X Y ?_⟩
  intro z i hi
  apply rowHit k b q z (X z) (Y z) r i (dx z i) (fun l => dy z l i)
  intro l
  rw [← e i hi l]
  simp only [cutEvent,px,py]

#print axioms rankBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
