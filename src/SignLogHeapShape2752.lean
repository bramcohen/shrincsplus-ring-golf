import SignLogHeapSeekRegs2752

/-!
The shape of the lower heap during the lazy search (`docs/reduction/RowShape2752.md`, worker 2,
4be63b6a81): child lengths at every join, the descent path, and one pending draw between an insert
and the pop.

`Shape l H r`, with `r = some n` exactly at a resume and `none` elsewhere. Put `A = H.active`,
`m j` the record count of frame `j`, and for a join `a` with `STEP(a) = 2i + b`: drawn child
`dr a = 2a + b`, partner `pa a = 2a + (1 − b)`, and `made a` = (CUR(a) ≠ 0, or `r` is some and
`a = A/2`).
* `path`: for `u` on the path from `A` up to the root (`UpPath`) with `u ≥ 2`, `u = dr (u/2)`,
  `CUR(u/2) = 0`, and room at `u/2` unless it is the root.
* `resume`: `r = some n` gives `A ≥ 2` and `m A = n + 1`.
* `drawn`, `partner`: at every join, `m (dr a) = i + [made a]` and `m (pa a) = i + b`.
* `cursor`: below the root, a nonzero CUR is partner slot `c` with `1 ≤ c ≤ i + b`.
* `root` (`RootClause`, the root addendum of the note, 702fe93740): when the root's draw is made,
  its drawn record (record `STEP(1)/2` of `dr 1`) has tag `t < 128`; a nonzero CUR(1) is the
  link field `x + 28` of an address `x` of the partner bucket list
  `P = tagged l (frame (pa 1)) (pa 1) t = U ++ x :: V` (`x` the last record consumed).

Preservation (one lemma per transition of the note, each over an arbitrary successor heap given
by its frame equations):
* `Shape.descend`: a descent from a join with zero CUR and room.
* `Shape.insert`: one record appended at the active frame, STEP and CUR kept; the successor is
  `some (old count)`. This covers `tipped`, `matched` and `appended`.
* `Shape.advance`: the row of `a` exhausted (STEP + 1, CUR 0, active `a`), either at `a = A` with
  `r = none` or at the popped parent `a = A/2` with `r = some n`.
* `Shape.hit`: the same two entries below the root, CUR saved at partner slot `c` with
  `1 ≤ c ≤ i + b`. `Shape.rootHit`: a hit of the root row, CUR saved as the link of the next
  bucket address `y` (`P = U ++ y :: W`).
* `Shape.root_cur`: with the active index at least 2 the root CUR is zero (the path passes
  through 2 or 3).
* `Shape.row_facts`, `Shape.resume_facts`: what a row reads, for the H4 and H5 entries.

No hypotheses beyond each lemma's own. These are statements about the logical heap only.
-/

namespace Alias29.U2752.LogHeap.Logical
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
set_option autoImplicit false

variable {l : Layer} {H H' : Heap} {a : ℕ}

/-- `u` is `A` or one of its ancestors. -/
def UpPath (A u : ℕ) : Prop := ∃ k, A / 2 ^ k = u

/-- The drawn child and the partner child of join `a`. -/
def Heap.dr (H : Heap) (a : ℕ) : ℕ := 2 * a + (H.frame a).step % 2
def Heap.pa (H : Heap) (a : ℕ) : ℕ := 2 * a + (1 - (H.frame a).step % 2)

/-- The draw of join `a` is made: saved in CUR, or pending at the parent of a resume. -/
def Heap.made (H : Heap) (r : Option ℕ) (a : ℕ) : Prop :=
  (H.frame a).cur ≠ 0 ∨ (r.isSome = true ∧ a = H.active / 2)

instance (H : Heap) (r : Option ℕ) (a : ℕ) : Decidable (H.made r a) := by
  unfold Heap.made; infer_instance

/-- The drawn record of the root (record `STEP(1)/2` of its drawn child), and its tag. -/
def Heap.rootRec (H : Heap) : Rec := (H.frame (H.dr 1)).recs.getD ((H.frame 1).step / 2) ⟨0,0,0,0,0,0⟩
def Heap.rootTag (H : Heap) : ℕ := H.rootRec.tag.toNat

/-- A nonzero root CUR is the link field of an address of the partner bucket list. -/
def RootCur (l : Layer) (H : Heap) : Prop :=
  (H.frame 1).cur ≠ 0 → ∃ U x V, tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag = U ++ x :: V ∧
    (H.frame 1).cur = (x + 28).truncate 32

/-- The root clauses of the shape. -/
def RootClause (l : Layer) (H : Heap) (r : Option ℕ) : Prop :=
  (H.made r 1 → H.rootTag < 128) ∧ RootCur l H

structure Shape (l : Layer) (H : Heap) (r : Option ℕ) : Prop where
  path : ∀ u, UpPath H.active u → 2 ≤ u →
    u = H.dr (u / 2) ∧ (H.frame (u / 2)).cur = 0 ∧
      (u / 2 ≠ 1 → (H.frame (u / 2)).recs.length < capacity l (u / 2))
  resume : ∀ n, r = some n → 2 ≤ H.active ∧ H.top.recs.length = n + 1
  drawn : ∀ a, 1 ≤ a → a < count l / 2 →
    (H.frame (H.dr a)).recs.length = (H.frame a).step / 2 + (if H.made r a then 1 else 0)
  partner : ∀ a, 1 ≤ a → a < count l / 2 →
    (H.frame (H.pa a)).recs.length = (H.frame a).step / 2 + (H.frame a).step % 2
  cursor : ∀ a, 2 ≤ a → a < count l / 2 → (H.frame a).cur ≠ 0 →
    ∃ c, 1 ≤ c ∧ c ≤ (H.frame a).step / 2 + (H.frame a).step % 2 ∧
      (H.frame a).cur = (recAddr l (H.pa a) c).truncate 32
  root : RootClause l H r

theorem UpPath.self (A : ℕ) : UpPath A A := ⟨0,by simp⟩

theorem UpPath.up {A u : ℕ} (h : UpPath A u) : UpPath A (u / 2) := by
  obtain ⟨k,e⟩ := h
  exact ⟨k+1,by rw [pow_succ,← Nat.div_div_eq_div_mul,e]⟩

theorem UpPath.le {A u : ℕ} (h : UpPath A u) : u ≤ A := by
  obtain ⟨k,e⟩ := h; rw [← e]; exact Nat.div_le_self _ _

/-- The path from a child: the child itself, or the path from its parent. -/
theorem UpPath.child {A u b : ℕ} (hb : b < 2) (h : UpPath (2 * A + b) u) :
    u = 2 * A + b ∨ UpPath A u := by
  obtain ⟨k,e⟩ := h
  cases k with
  | zero => left; simpa using e.symm
  | succ k =>
    right
    refine ⟨k,?_⟩
    rw [← e,pow_succ,Nat.mul_comm (2 ^ k) 2,← Nat.div_div_eq_div_mul]
    congr 1
    omega

/-- The path from a parent lies on the path from the child. -/
theorem UpPath.of_parent {A u : ℕ} (h : UpPath (A / 2) u) : UpPath A u := by
  obtain ⟨k,e⟩ := h
  exact ⟨k+1,by rw [pow_succ,Nat.mul_comm (2 ^ k) 2,← Nat.div_div_eq_div_mul,e]⟩

theorem made_none (H : Heap) (a : ℕ) : H.made none a ↔ (H.frame a).cur ≠ 0 := by
  simp [Heap.made]

theorem dr_ne_pa (H : Heap) (a : ℕ) : H.dr a ≠ H.pa a := by
  unfold Heap.dr Heap.pa; omega

theorem dr_half (H : Heap) (a : ℕ) : H.dr a / 2 = a := by unfold Heap.dr; omega
theorem pa_half (H : Heap) (a : ℕ) : H.pa a / 2 = a := by unfold Heap.pa; omega

theorem count_four (l : Layer) : 4 ≤ count l / 2 := by cases l <;> decide

/-- Every index from 2 up has an ancestor at 2 or 3. -/
theorem up_two (A : ℕ) (h : 2 ≤ A) : ∃ u, UpPath A u ∧ 2 ≤ u ∧ u / 2 = 1 := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    by_cases h4 : A < 4
    · exact ⟨A,UpPath.self A,h,by omega⟩
    · obtain ⟨u,hu,h2,h1⟩ := ih (A / 2) (by omega) (by omega)
      exact ⟨u,hu.of_parent,h2,h1⟩

/-- With the active index at least 2, the root CUR is zero. -/
theorem Shape.root_cur {r : Option ℕ} (sh : Shape l H r) (two : 2 ≤ H.active) :
    (H.frame 1).cur = 0 := by
  obtain ⟨u,hu,h2,h1⟩ := up_two H.active two
  have := (sh.path u hu h2).2.1
  rwa [h1] at this

/-- The root's bucket data depend only on its STEP and the record lists. -/
theorem root_eqs (st1 : (H'.frame 1).step = (H.frame 1).step)
    (fr : ∀ j, (H'.frame j).recs = (H.frame j).recs) :
    H'.pa 1 = H.pa 1 ∧ H'.rootTag = H.rootTag ∧
      tagged l (H'.frame (H'.pa 1)) (H'.pa 1) H'.rootTag =
        tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag := by
  have drE : H'.dr 1 = H.dr 1 := by unfold Heap.dr; rw [st1]
  have paE : H'.pa 1 = H.pa 1 := by unfold Heap.pa; rw [st1]
  have tg : H'.rootTag = H.rootTag := by unfold Heap.rootTag Heap.rootRec; rw [drE,fr,st1]
  refine ⟨paE,tg,?_⟩
  rw [paE,tg]; simp only [tagged,fr]

/-- The root clauses move to a heap with the same root frame and record lists. -/
theorem root_keep {r r' : Option ℕ} (rc : RootClause l H r) (f1 : H'.frame 1 = H.frame 1)
    (fr : ∀ j, (H'.frame j).recs = (H.frame j).recs) (mk : H'.made r' 1 → H.made r 1) :
    RootClause l H' r' := by
  obtain ⟨_,tg,tl⟩ := root_eqs (l := l) (by rw [f1]) fr
  refine ⟨fun m => tg ▸ rc.1 (mk m),fun c => ?_⟩
  rw [f1] at c ⊢
  rw [tl]; exact rc.2 c

/-- The root clauses hold vacuously with root CUR zero and the root's draw not made. -/
theorem root_vac {r : Option ℕ} (c0 : (H.frame 1).cur = 0) (m : ¬ H.made r 1) : RootClause l H r :=
  ⟨fun h => absurd h m,fun h => absurd c0 h⟩

/-- A descent from a join with zero CUR and room keeps the shape. -/
theorem Shape.descend (sh : Shape l H none) (cur : H.top.cur = 0)
    (room : H.active ≠ 1 → H.top.recs.length < capacity l H.active) :
    Shape l H.descend none := by
  have fr : H.descend.frame = H.frame := rfl
  have mk (b : ℕ) : H.descend.made none b ↔ H.made none b := by
    rw [made_none,made_none]; rfl
  refine ⟨fun u hu two => ?_,(fun n e => by cases e),fun b h1 hb => ?_,fun b h1 hb => ?_,
    fun b h1 hb => ?_,root_keep sh.root rfl (fun _ => rfl) (fun m => (mk 1).1 m)⟩
  · have hs : H.descend.active = 2 * H.active + H.top.step % 2 := rfl
    rw [hs] at hu
    rcases hu.child (Nat.mod_lt _ (by decide)) with e|e
    · have h2 : u / 2 = H.active := by rw [e]; omega
      simp only [fr,h2]
      exact ⟨by rw [e]; rfl,cur,room⟩
    · simp only [fr]
      exact sh.path u e two
  · have := sh.drawn b h1 hb
    simp only [fr]
    unfold Heap.dr at this ⊢
    rw [show (if H.descend.made none b then 1 else 0) = (if H.made none b then 1 else 0) from
      if_congr (mk b) rfl rfl]
    exact this
  · simp only [fr]; exact sh.partner b h1 hb
  · simp only [fr]; exact sh.cursor b h1 hb

/-- One record appended at the active frame, STEP and CUR kept. -/
theorem Shape.insert (sh : Shape l H none) (two : 2 ≤ H.active)
    (act : H'.active = H.active) (same : ∀ j, j ≠ H.active → H'.frame j = H.frame j)
    (len : (H'.frame H.active).recs.length = H.top.recs.length + 1)
    (step : (H'.frame H.active).step = H.top.step) (cur : (H'.frame H.active).cur = H.top.cur)
    (tag : H.active / 2 = 1 →
      ((H'.frame H.active).recs.getD H.top.recs.length ⟨0,0,0,0,0,0⟩).tag.toNat < 128) :
    Shape l H' (some H.top.recs.length) := by
  have st (j : ℕ) : (H'.frame j).step = (H.frame j).step := by
    by_cases e : j = H.active
    · rw [e]; exact step
    · rw [same j e]
  have cu (j : ℕ) : (H'.frame j).cur = (H.frame j).cur := by
    by_cases e : j = H.active
    · rw [e]; exact cur
    · rw [same j e]
  have drE (b : ℕ) : H'.dr b = H.dr b := by unfold Heap.dr; rw [st]
  have paE (b : ℕ) : H'.pa b = H.pa b := by unfold Heap.pa; rw [st]
  have top : H.active = H.dr (H.active / 2) ∧ (H.frame (H.active / 2)).cur = 0 :=
    ⟨(sh.path _ (UpPath.self _) two).1,(sh.path _ (UpPath.self _) two).2.1⟩
  have c1 : (H'.frame 1).cur = 0 := by rw [cu]; exact sh.root_cur two
  refine ⟨fun u hu two' => ?_,fun n e => ?_,fun b h1 hb => ?_,fun b h1 hb => ?_,
    fun b h1 hb => ?_,⟨fun m => ?_,fun c => absurd c1 c⟩⟩
  rotate_right
  · rcases m with m | ⟨_,m⟩
    · exact absurd c1 m
    rw [act] at m
    have hd : H.dr 1 = H.active := by rw [m]; exact top.1.symm
    have c0 : (H.frame 1).cur = 0 := sh.root_cur two
    have old := sh.drawn 1 le_rfl (by have := count_four l; omega)
    have m0 : ¬ H.made none 1 := by rw [made_none]; exact fun h => h c0
    rw [if_neg m0,hd] at old
    have i0 : (H.frame 1).step / 2 = H.top.recs.length := by
      have : H.top.recs.length = (H.frame H.active).recs.length := rfl
      omega
    have d' : H'.dr 1 = H.active := by rw [drE,hd]
    unfold Heap.rootTag Heap.rootRec
    rw [d',st,i0]
    exact tag m.symm
  · rw [act] at hu
    have hne : u / 2 ≠ H.active := by have := hu.le; omega
    rw [same _ hne,drE]
    exact sh.path u hu two'
  · cases e
    refine ⟨act ▸ two,?_⟩
    change (H'.frame H'.active).recs.length = _
    rw [act,len]
  · rw [drE,st]
    have old := sh.drawn b h1 hb
    by_cases hb2 : b = H.active / 2
    · have d : H.dr b = H.active := by rw [hb2]; exact top.1.symm
      have c0 : (H.frame b).cur = 0 := by rw [hb2]; exact top.2
      have m0 : ¬ H.made none b := by rw [made_none]; exact fun h => h c0
      have m1 : H'.made (some H.top.recs.length) b := .inr ⟨rfl,by rw [act]; exact hb2⟩
      rw [if_neg m0,d] at old
      rw [d,len,if_pos m1]
      change H.top.recs.length + 1 = _
      have : H.top.recs.length = (H.frame b).step / 2 := by
        change (H.frame H.active).recs.length = _; omega
      omega
    · have d : H.dr b ≠ H.active := by
        intro e; apply hb2; rw [← e,dr_half]
      rw [same _ d]
      have mk : H'.made (some H.top.recs.length) b ↔ H.made none b := by
        rw [made_none]
        unfold Heap.made
        rw [cu,act]
        constructor
        · rintro (h|⟨_,h⟩); exact h; exact absurd h hb2
        · exact .inl
      rw [if_congr mk rfl rfl]
      exact old
  · rw [paE,st]
    have p : H.pa b ≠ H.active := by
      intro e
      have hb2 : b = H.active / 2 := by rw [← e,pa_half]
      apply dr_ne_pa H b
      rw [e,hb2]; exact top.1.symm
    rw [same _ p]
    exact sh.partner b h1 hb
  · rw [cu,paE,st]
    exact sh.cursor b h1 hb

/-- Which row entry: the active join itself, or the parent popped after an insert. -/
def RowEntry (H : Heap) (r : Option ℕ) (a : ℕ) : Prop :=
  (r = none ∧ a = H.active) ∨ (r.isSome = true ∧ 2 ≤ H.active ∧ a = H.active / 2)

theorem RowEntry.up {H : Heap} {r : Option ℕ} {a u : ℕ} (e : RowEntry H r a) (h : UpPath a u) :
    UpPath H.active u := by
  rcases e with ⟨_,rfl⟩|⟨_,_,rfl⟩
  · exact h
  · exact h.of_parent

/-- The successor frames of a row at join `a` (active `a`, only frame `a` changed, its records
kept). -/
structure RowNext (H H' : Heap) (a : ℕ) : Prop where
  act : H'.active = a
  same : ∀ j, j ≠ a → H'.frame j = H.frame j
  recs : (H'.frame a).recs = (H.frame a).recs

theorem RowNext.recs_eq (n : RowNext H H' a) (j : ℕ) : (H'.frame j).recs = (H.frame j).recs := by
  by_cases e : j = a
  · rw [e,n.recs]
  · rw [n.same j e]

theorem RowNext.len (n : RowNext H H' a) (j : ℕ) :
    (H'.frame j).recs.length = (H.frame j).recs.length := by
  by_cases e : j = a
  · rw [e,n.recs]
  · rw [n.same j e]

/-- The path above the row's join is untouched. -/
private theorem row_path {r : Option ℕ} (sh : Shape l H r) (e : RowEntry H r a) (n : RowNext H H' a) :
    ∀ u, UpPath H'.active u → 2 ≤ u →
      u = H'.dr (u / 2) ∧ (H'.frame (u / 2)).cur = 0 ∧
        (u / 2 ≠ 1 → (H'.frame (u / 2)).recs.length < capacity l (u / 2)) := by
  intro u hu two
  rw [n.act] at hu
  have hne : u / 2 ≠ a := by have := hu.le; omega
  have drE : H'.dr (u / 2) = H.dr (u / 2) := by unfold Heap.dr; rw [n.same _ hne]
  rw [n.same _ hne,drE]
  exact sh.path u (e.up hu) two

/-- Away from the row's join the made bit is the CUR test. -/
private theorem made_off {r : Option ℕ} (e : RowEntry H r a) {b : ℕ} (hb : b ≠ a) :
    H.made r b ↔ (H.frame b).cur ≠ 0 := by
  unfold Heap.made
  rcases e with ⟨rfl,_⟩|⟨_,_,rfl⟩
  · simp
  · constructor
    · rintro (h|⟨_,h⟩); exact h; exact absurd h hb
    · exact .inl

/-- At the row's join the draw is made. -/
theorem RowEntry.made {r : Option ℕ} (e : RowEntry H r a) (c : r = none → (H.frame a).cur ≠ 0) :
    H.made r a := by
  rcases e with ⟨h,rfl⟩|⟨h,_,rfl⟩
  · exact .inl (c h)
  · exact .inr ⟨h,rfl⟩

private theorem off_node {r : Option ℕ} (sh : Shape l H r) (e : RowEntry H r a) (n : RowNext H H' a)
    {b : ℕ} (hb : b ≠ a) (h1 : 1 ≤ b) (hc : b < count l / 2) :
    (H'.frame (H'.dr b)).recs.length = (H'.frame b).step / 2 + (if H'.made none b then 1 else 0) ∧
    (H'.frame (H'.pa b)).recs.length = (H'.frame b).step / 2 + (H'.frame b).step % 2 ∧
    (2 ≤ b → (H'.frame b).cur ≠ 0 → ∃ c, 1 ≤ c ∧ c ≤ (H'.frame b).step / 2 + (H'.frame b).step % 2 ∧
      (H'.frame b).cur = (recAddr l (H'.pa b) c).truncate 32) := by
  have fb := n.same b hb
  have drE : H'.dr b = H.dr b := by unfold Heap.dr; rw [fb]
  have paE : H'.pa b = H.pa b := by unfold Heap.pa; rw [fb]
  have mk : H'.made none b ↔ H.made r b := by rw [made_none,made_off e hb,fb]
  refine ⟨?_,?_,?_⟩
  · rw [drE,n.len,fb,if_congr mk rfl rfl]; exact sh.drawn b h1 hc
  · rw [paE,n.len,fb]; exact sh.partner b h1 hc
  · intro b2; rw [paE,fb]; exact sh.cursor b b2 hc

/-- Away from the root the root clauses carry over. -/
private theorem root_off {r : Option ℕ} (sh : Shape l H r) (e : RowEntry H r a) (n : RowNext H H' a)
    (a1 : a ≠ 1) : RootClause l H' none :=
  root_keep sh.root (n.same 1 (Ne.symm a1)) n.recs_eq (fun m => by
    rw [made_none,n.same 1 (Ne.symm a1)] at m
    exact (made_off e (Ne.symm a1)).2 m)

/-- The row of `a` exhausted: STEP + 1, CUR 0. -/
theorem Shape.advance {r : Option ℕ} (sh : Shape l H r) (e : RowEntry H r a)
    (h1 : 1 ≤ a) (hc : a < count l / 2) (mk : H.made r a) (n : RowNext H H' a)
    (step : (H'.frame a).step = (H.frame a).step + 1) (cur : (H'.frame a).cur = 0) :
    Shape l H' none := by
  have rt : RootClause l H' none := by
    by_cases a1 : a = 1
    · subst a1
      exact root_vac cur (by rw [made_none,cur]; exact fun h => h rfl)
    · exact root_off sh e n a1
  refine ⟨row_path sh e n,(fun _ e => by cases e),fun b b1 hb => ?_,fun b b1 hb => ?_,
    fun b b1 hb => ?_,rt⟩
  · by_cases ba : b = a
    · subst ba
      have d := sh.drawn b b1 hb
      have p := sh.partner b b1 hb
      rw [if_pos mk] at d
      have m0 : ¬ H'.made none b := by rw [made_none,cur]; exact fun h => h rfl
      rw [if_neg m0,step,n.len]
      rcases Nat.mod_two_eq_zero_or_one (H.frame b).step with q|q
      · have e1 : H'.dr b = H.pa b := by unfold Heap.dr Heap.pa; rw [step]; omega
        rw [e1,p]; omega
      · have e1 : H'.dr b = H.pa b := by unfold Heap.dr Heap.pa; rw [step]; omega
        rw [e1,p]; omega
    · exact (off_node sh e n ba b1 hb).1
  · by_cases ba : b = a
    · subst ba
      have d := sh.drawn b b1 hb
      rw [if_pos mk] at d
      rw [n.len,step]
      have e1 : H'.pa b = H.dr b := by unfold Heap.dr Heap.pa; rw [step]; omega
      rw [e1,d]; omega
    · exact (off_node sh e n ba b1 hb).2.1
  · by_cases ba : b = a
    · subst ba; rw [cur]; exact fun h => absurd rfl h
    · exact (off_node sh e n ba (by omega) hb).2.2 b1

/-- A hit in the row of `a`: CUR saved at partner slot `c`. -/
theorem Shape.hit {r : Option ℕ} (sh : Shape l H r) (e : RowEntry H r a)
    (h2 : 2 ≤ a) (hc : a < count l / 2) (mk : H.made r a) (n : RowNext H H' a)
    (step : (H'.frame a).step = (H.frame a).step) {c : ℕ} (c1 : 1 ≤ c)
    (c2 : c ≤ (H.frame a).step / 2 + (H.frame a).step % 2)
    (cur : (H'.frame a).cur = (recAddr l (H.pa a) c).truncate 32)
    (nz : (recAddr l (H.pa a) c).truncate 32 ≠ 0) :
    Shape l H' none := by
  have drE : H'.dr a = H.dr a := by unfold Heap.dr; rw [step]
  have paE : H'.pa a = H.pa a := by unfold Heap.pa; rw [step]
  refine ⟨row_path sh e n,(fun _ e => by cases e),fun b b1 hb => ?_,fun b b1 hb => ?_,
    fun b b1 hb => ?_,root_off sh e n (by omega)⟩
  · by_cases ba : b = a
    · subst ba
      have d := sh.drawn b b1 hb
      have m1 : H'.made none b := by rw [made_none,cur]; exact nz
      rw [if_pos mk] at d
      rw [if_pos m1,drE,n.len,step]
      exact d
    · exact (off_node sh e n ba b1 hb).1
  · by_cases ba : b = a
    · subst ba; rw [paE,n.len,step]; exact sh.partner b b1 hb
    · exact (off_node sh e n ba b1 hb).2.1
  · by_cases ba : b = a
    · subst ba
      intro _
      exact ⟨c,c1,by rw [step]; exact c2,by rw [cur,paE]⟩
    · exact (off_node sh e n ba (by omega) hb).2.2 b1

/-- A hit of the root row: CUR saved as the link of the next bucket address `y`. -/
theorem Shape.rootHit {r : Option ℕ} (sh : Shape l H r) (e : RowEntry H r 1) (mk : H.made r 1)
    (n : RowNext H H' 1) (step : (H'.frame 1).step = (H.frame 1).step)
    {U W : List Word} {y : Word}
    (split : tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag = U ++ y :: W)
    (cur : (H'.frame 1).cur = (y + 28).truncate 32) (nz : (y + 28).truncate 32 ≠ 0) :
    Shape l H' none := by
  have hc : 1 < count l / 2 := by have := count_four l; omega
  have drE : H'.dr 1 = H.dr 1 := by unfold Heap.dr; rw [step]
  obtain ⟨paE,tg,tl⟩ := root_eqs (l := l) step n.recs_eq
  refine ⟨row_path sh e n,(fun _ e => by cases e),fun b b1 hb => ?_,fun b b1 hb => ?_,
    fun b b2 hb => ?_,⟨fun _ => tg ▸ sh.root.1 mk,fun _ => ⟨U,y,W,tl.trans split,cur⟩⟩⟩
  · by_cases ba : b = 1
    · subst ba
      have d := sh.drawn 1 b1 hb
      have m1 : H'.made none 1 := by rw [made_none,cur]; exact nz
      rw [if_pos mk] at d
      rw [if_pos m1,drE,n.len,step]
      exact d
    · exact (off_node sh e n ba b1 hb).1
  · by_cases ba : b = 1
    · subst ba; rw [paE,n.len,step]; exact sh.partner 1 b1 hb
    · exact (off_node sh e n ba b1 hb).2.1
  · exact (off_node sh e n (by omega) (by omega) hb).2.2 b2

/-- What a row at join `a` reads: the drawn record `STEP/2`, the partner slots up to
`STEP/2 + STEP mod 2`, and the STEP bound of `remaining_advance`. -/
theorem Shape.row_facts {r : Option ℕ} (sh : Shape l H r) (h1 : 1 ≤ a) (hc : a < count l / 2)
    (mk : H.made r a) (room : (H.frame (2 * a)).recs.length ≤ capacity l (2 * a)) :
    (H.frame a).step / 2 < (H.frame (H.dr a)).recs.length ∧
    (H.frame (H.pa a)).recs.length = (H.frame a).step / 2 + (H.frame a).step % 2 ∧
    (H.frame a).step < 2 * capacity l (2 * a) + 1 := by
  have d := sh.drawn a h1 hc
  have p := sh.partner a h1 hc
  rw [if_pos mk] at d
  refine ⟨by omega,p,?_⟩
  rcases Nat.mod_two_eq_zero_or_one (H.frame a).step with q|q
  · have : H.dr a = 2 * a := by unfold Heap.dr; omega
    rw [this] at d; omega
  · have : H.pa a = 2 * a := by unfold Heap.pa; omega
    rw [this] at p; omega

/-- At a resume the popped parent's drawn child is the active frame, with the pending record
at index `n = STEP/2`, and the parent has room unless it is the root. -/
theorem Shape.resume_facts {n : ℕ} (sh : Shape l H (some n)) :
    2 ≤ H.active ∧ H.dr (H.active / 2) = H.active ∧ (H.frame (H.active / 2)).cur = 0 ∧
    (H.active / 2 ≠ 1 →
      (H.frame (H.active / 2)).recs.length < capacity l (H.active / 2)) ∧
    H.top.recs.length = n + 1 := by
  obtain ⟨two,len⟩ := sh.resume n rfl
  obtain ⟨d,c,rm⟩ := sh.path _ (UpPath.self _) two
  exact ⟨two,d.symm,c,rm,len⟩

/-- What the descend branch of the dispatch knows. -/
theorem descend_facts (hc : seekCase l H = .descend) :
    H.top.cur = 0 ∧ (H.active ≠ 1 → H.top.recs.length < capacity l H.active) := by
  unfold seekCase at hc
  by_cases a1 : H.active = 1
  · rw [if_pos a1] at hc
    by_cases c : H.top.cur ≠ 0
    · rw [if_pos c] at hc; cases hc
    · exact ⟨not_not.1 c,fun h => absurd a1 h⟩
  · rw [if_neg a1] at hc
    by_cases f : capacity l H.active ≤ H.top.recs.length
    · rw [if_pos f] at hc; cases hc
    · rw [if_neg f] at hc
      by_cases t : count l / 2 ≤ H.active
      · rw [if_pos t] at hc; cases hc
      · rw [if_neg t] at hc
        by_cases c : H.top.cur ≠ 0
        · rw [if_pos c] at hc; cases hc
        · exact ⟨not_not.1 c,fun _ => by omega⟩

/-- A row dispatch has a saved CUR. -/
theorem row_cur (hc : seekCase l H = .row) : H.top.cur ≠ 0 := by
  unfold seekCase at hc
  by_cases a1 : H.active = 1
  · rw [if_pos a1] at hc
    by_cases c : H.top.cur ≠ 0
    · exact c
    · rw [if_neg c] at hc; cases hc
  · rw [if_neg a1] at hc
    by_cases f : capacity l H.active ≤ H.top.recs.length
    · rw [if_pos f] at hc; cases hc
    · rw [if_neg f] at hc
      by_cases t : count l / 2 ≤ H.active
      · rw [if_pos t] at hc; cases hc
      · rw [if_neg t] at hc
        by_cases c : H.top.cur ≠ 0
        · exact c
        · rw [if_neg c] at hc; cases hc

/-- `Shape.insert` for a heap that replaces the active frame by `F`. -/
theorem Shape.insert_update (sh : Shape l H none) (two : 2 ≤ H.active) {F : Frame} {veto : Bool}
    (len : F.recs.length = H.top.recs.length + 1) (step : F.step = H.top.step) (cur : F.cur = H.top.cur)
    (tag : H.active / 2 = 1 → (F.recs.getD H.top.recs.length ⟨0,0,0,0,0,0⟩).tag.toNat < 128) :
    Shape l { frame := Function.update H.frame H.active F, active := H.active, veto := veto }
      (some H.top.recs.length) :=
  sh.insert two rfl (fun j e => by simp only [Function.update_apply,if_neg e])
    (by simp only [Function.update_self]; exact len) (by simp only [Function.update_self]; exact step)
    (by simp only [Function.update_self]; exact cur)
    (fun h => by simp only [Function.update_self]; exact tag h)

end Alias29.U2752.LogHeap.Logical
