import Uniform2754IncompleteSelected
import Uniform2754IncompleteExtension

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {k : Fin 3} {n i : ℕ} {x : Ticket} {b : Bucket n}

def missed (k : Fin 3) (x : Ticket) (b : Bucket n) (j : ℕ) :=
  ¬Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) j

/-- Exactly one chosen parent for each child of an earlier nondirect slot. -/
structure Plan (k : Fin 3) (i : ℕ) (x : Ticket) (b : Bucket n) where
  pick : ℕ → Bool → Fin n
  pair : ∀ j, j < i → missed k x b j → ∀ c,
    Pair ((Event.path k (b (pick j c))).site (j+1)) (step (Sibling (Event.path k x) j) c)

def planOf (hn : 0 < n)
    (first : First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i) :
    Plan k i x b := by
  have get (j : ℕ) (c : Bool) : ∃ a : Fin n, j < i → missed k x b j →
      Pair ((Event.path k (b a)).site (j+1)) (step (Sibling (Event.path k x) j) c) := by
    by_cases h : j < i ∧ missed k x b j
    · obtain ⟨a,ha⟩ := ((first.2.2.2 j h.1).resolve_left h.2) c
      exact ⟨a,fun _ _ => ha⟩
    exact ⟨⟨0,hn⟩,fun u v => (h ⟨u,v⟩).elim⟩
  exact ⟨fun j c => (get j c).choose,fun j hj miss c => (get j c).choose_spec hj miss⟩

namespace Plan
variable (P : Plan k i x b)

/-- One direct witness on a successful date, or the two selected parents on a miss. -/
def action (j : Fin i) : Action n :=
  if h : missed k x b j.val then .inr (P.pick j.val)
  else .inl (hasWinner (not_not.mp h)).choose

theorem actionWin {j : Fin i} {w : Fin n × Bool} (eq : P.action j = .inl w) :
    wins k x b j.val w := by
  unfold action at eq
  split at eq
  · contradiction
  rename_i h
  rw [←Sum.inl.inj eq]
  exact (hasWinner (not_not.mp h)).choose_spec

theorem actionPair {j : Fin i} {f : Bool → Fin n} (eq : P.action j = .inr f) :
    missed k x b j.val ∧ P.pick j.val = f := by
  unfold action at eq
  split at eq
  · exact ⟨by assumption,Sum.inr.inj eq⟩
  contradiction

def required (a : Fin n) (s : ℕ) : Prop :=
  s ≤ i+1 ∧ observed (centered k x b a) (logged P.action a) s

theorem contact {a : Fin n} {s : ℕ} (pos : s ≠ 0) (req : P.required a s) :
  (∃ j, j ≤ i ∧ s = j+1 ∧ ordinary (Event.path k (b a)) (Event.path k x) j) ∨
  (∃ j c, j < i ∧ missed k x b j ∧ P.pick j c = a ∧ s = j+2) := by
  cases s with
  | zero => contradiction
  | succ t =>
    obtain ⟨le,h⟩ := req
    rw [observed,logged] at h
    rcases h with ⟨_,center⟩ | ⟨u,c,e,sel⟩ | ⟨u,f,c,e,sel,id⟩
    · exact Or.inl ⟨t,by omega,rfl,continueOrdinary center⟩
    · have win := P.actionWin sel
      subst t
      refine Or.inl ⟨u.val,by omega,rfl,?_⟩
      cases c
      · simp only [wins,Bool.false_eq_true,if_false] at win
        exact Or.inr (Or.inr win.1)
      exact Or.inr (Or.inl win)
    obtain ⟨miss,eq⟩ := P.actionPair sel
    exact Or.inr ⟨u.val,c,u.isLt,miss,(congrFun eq c).trans id,by omega⟩

def dates (a : Fin n) := insert 0 ((range (i+2)).filter (P.required a))
def stop (a : Fin n) := (P.dates a).max' ⟨0,mem_insert_self ..⟩

theorem last (a : Fin n) : P.stop a = 0 ∨ P.stop a < i+2 ∧ P.required a (P.stop a) := by
  have h : P.stop a ∈ P.dates a := max'_mem _ _
  simpa only [dates,mem_insert,mem_filter,mem_range] using h

theorem bound (a : Fin n) : P.stop a ≤ i+1 := by
  rcases P.last a with h|⟨h,_⟩ <;> omega

theorem keeps {a : Fin n} {s : ℕ} (h : P.required a s) : s ≤ P.stop a := by
  apply le_max'
  apply mem_insert_of_mem
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.1),h⟩

theorem near (a : Fin n) (pos : P.stop a ≠ 0) :
    ∃ d : ℤ, -4 ≤ d ∧ d ≤ 4 ∧ pin (Event.path k (b a)) (Event.path k x) i (P.stop a) d := by
  rcases P.contact pos ((P.last a).resolve_left pos).2 with ⟨j,_,e,h⟩|⟨j,c,hj,m,rfl,e⟩
  · rw [e]
    exact ordinary_near h
  rw [e]
  exact repair_near (P.pair j hj m c)

theorem unique (a : Fin n) (atEnd : P.stop a = i+1)
    (hit : pin (Event.path k (b a)) (Event.path k x) i (i+1) 1) :
    a = P.pick (i-1) (!(Event.path k x).dir i) := by
  rcases P.contact (by omega : P.stop a ≠ 0) ((P.last a).resolve_left (by omega)).2 with ⟨j,_,e,h⟩|⟨j,c,hj,m,rfl,e⟩
  · have eq : j = i := by omega
    subst j
    exact (ordinary_not_one h hit).elim
  have eq : i = j+1 := by omega
  subst i
  have off : (Event.path k (b (P.pick j c))).site (j+1) ≠ Sibling (Event.path k x) j :=
    fun h => m (Or.inl ⟨_,h⟩)
  have hc := repair_one (P.pair j hj m c) off hit
  exact congrArg (P.pick j) hc


/-- Positive cylinder. Negative tests involving unused directions are
discarded after choosing the witnesses. No rank past i is read. -/
def box (a : Fin n) (y : Ticket) :=
  if P.stop a = 0 then Event.owner k y ≠ Event.owner k x
  else (∀ t ≤ P.stop a, (Event.path k y).site t = (Event.path k (b a)).site t) ∧
    ∀ j ≤ i, Event.digits y j = Event.digits (b a) j

theorem contains : history P.box b := by
  intro a
  unfold box
  split
  · rename_i h
    intro same
    have atStart : (Event.path k (b a)).site 0 = (Event.path k x).site 0 :=
      Fin.ext (congrArg (@Fin.val (Event.width k)) same)
    have one := P.keeps (a:=a) (s:=1) ⟨by omega,Or.inl ⟨trivial,atStart⟩⟩
    omega
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem openAt (hi : i < 44) (a : Fin n) : Exposed k (i+1) (P.box a) := by
  intro t ht n y bits h
  unfold box at h ⊢
  split at h <;> rename_i e
  · rw [if_pos e]
    have eq : Event.owner k (Wide.replace y t bits) = Event.owner k y :=
      Fin.ext (congrArg (fun z : Fin 64 => z.val % Event.width k) (Wide.owner y t bits))
    rwa [eq]
  rw [if_neg e]
  have l := P.bound a
  refine ⟨fun u hu => (Wide.start k y t bits (by omega) (by omega)).trans (h.1 u hu), ?_⟩
  unfold Event.digits
  rw [Wide.ranks]
  exact h.2

theorem stableAt (hi : i < 44) (a : Fin n) (s t : ℕ)
    (hs : P.stop a ≤ s) (ht : s ≤ t) : stableUntil k s t (P.box a) := by
  intro y bits h
  unfold box at h ⊢
  split at h <;> rename_i e
  · rw [if_pos e]
    have eq : Event.owner k (Window.rewriteBits k (t-min 11 (t-s)) y bits) = Event.owner k y := by
      change (draw k (Window.rewriteBits k _ y bits)).1.1 = (draw k y).1.1
      rw [Window.rewriteBits, Equiv.apply_symm_apply]
      rfl
    rwa [eq]
  rw [if_neg e]
  have l := P.bound a
  constructor
  · intro u hu
    rw [← drawSite k _ _ (by omega : u≤44), Window.rewriteBits, Equiv.apply_symm_apply,
      Window.patchStart k _ _ _ _ (by omega), drawSite k _ _ (by omega : u≤44)]
    exact h.1 u hu
  have eq : (draw k (Window.rewriteBits k (t-min 11 (t-s)) y bits)).2.1 = (draw k y).2.1 := by
    rw [Window.rewriteBits, Equiv.apply_symm_apply]
  exact fun j hj => (congrFun (congrArg Paths.ordinary eq) j).trans (h.2 j hj)

/-- Only a selected earlier pair can force an exceptional inner stop.
The center class has its own fee, independent of its departure age. -/
def incoming (hi : i < 44) : Incoming k n i x P.box := by
  let U := univ.filter fun a => P.stop a = 0
  let C := univ.filter fun a => P.stop a = i+1 ∧
    (Event.path k (b a)).site (i+1) = (Event.path k x).site (i+1)
  have center (a : Fin n) (h : a ∈ C) : P.stop a = i+1 :=
    (mem_filter.mp h).2.1
  have nonzero (a : Fin n) (h : a ∉ U ∪ C) : P.stop a ≠ 0 :=
    fun e => h (mem_union_left C (mem_filter.mpr ⟨mem_univ _,e⟩))
  let D := fun a => if h : P.stop a = 0 then (0 : ℤ) else (P.near a h).choose
  have spec (a : Fin n) (h : a ∉ U ∪ C) :
      -4 ≤ D a ∧ D a ≤ 4 ∧ pin (Event.path k (b a)) (Event.path k x) i (P.stop a) (D a) := by
    simp only [D, dif_neg (nonzero a h)]
    exact (P.near a (nonzero a h)).choose_spec
  refine ⟨U,C,P.stop,D,innerOf (Fin.pos (P.pick 0 false)) i P.stop D,?_,P.openAt hi,?_,?_,
    fun a _ t ht _ => P.stableAt hi a _ t (P.bound a) ht,?_,?_,?_,
    fun a _ t ht _ => P.stableAt hi a _ t le_rfl ((P.bound a).trans ht)⟩
  · apply disjoint_left.mpr
    intro a hc hu
    have e := center a hc
    have z : P.stop a = 0 := (mem_filter.mp hu).2
    omega
  · intro a ha
    funext y
    simp only [box, if_pos (show P.stop a = 0 from (mem_filter.mp ha).2)]
  · intro a ha y hy
    have e := center a ha
    rw [box, if_neg (by omega : P.stop a ≠ 0)] at hy
    exact (hy.1 _ e.ge).trans (mem_filter.mp ha).2.2
  · intro a ha
    exact ⟨Nat.one_le_iff_ne_zero.mpr (nonzero a ha), P.bound a, (spec a ha).1, (spec a ha).2.1⟩
  · intro a ha y hy
    rw [box, if_neg (nonzero a ha)] at hy
    rw [hy.1 _ le_rfl]
    exact (spec a ha).2.2
  intro a ha atEnd one
  refine innerOfEq (u:=P.pick (i-1) (!(Event.path k x).dir i)) _ ?_ atEnd one
  intro z endAt hit
  have ne : P.stop z ≠ 0 := by omega
  have pinAt := (P.near z ne).choose_spec.2.2
  have ed : (P.near z ne).choose = 1 := by simpa only [D,dif_neg ne] using hit
  rw [ed,endAt] at pinAt
  exact P.unique z endAt pinAt

#print axioms incoming
#print axioms contains
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
