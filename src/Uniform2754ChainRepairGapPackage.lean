import Alias29ContactsPairCutCombine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {a w y : Path} {s rad d : ℕ} {r : Choice}
theorem silence (e : Released a w (s+d) rad) (hr : rad ≤ 4) :
    ∀ n,d ≤ n → n < 4 → slot a w s n=.silent := by
  apply quiet
  · apply Bool.eq_false_iff.mpr
    intro h
    have b := (sameCenter ..).mp h
    obtain ⟨v,g,z,l,u⟩ := e
    rw [b] at g
    unfold Geometry.same at g
    omega
  intro n l u
  apply Bool.eq_false_iff.mpr
  intro h
  have k := (arrivalEq ..).mp h
  rw [show s+n=s+d+(n-d) by omega] at k
  have c := ageDemand e (Or.inl k)
  omega

def Prefix (N : ℕ) (a y : Path) :=
  (∀ t,t ≤ N → a.site t=y.site t) ∧ (∀ t,t < N → a.dir t=y.dir t)

theorem sameRun (m : Choice.Matches a w s r) (h : Prefix (s+r.shape.finalBit) a y) :
    Choice.Matches y w s r := by
  have bound : r.radius ≤ 4 := by
    cases r <;> simp [Choice.radius] <;> split <;> decide
  have rest : Models y w s r.run := by
    refine ⟨m.1.1,fun n u => ?_⟩
    rw [←m.1.2 n u]
    by_cases c : n<r.shape.finalBit
    · unfold slot event
      rw [h.1 (s+n) (by omega),h.2 (s+n) (by omega)]
    have active : r.shape≠.dark := by
      intro t
      rw [t] at c
      change ¬n<4 at c
      contradiction
    have off : (r.shape.atSlot 3).live ≠ true := by
      intro live
      rw [(liveStop (Choice.valid m) live).1] at c
      omega
    have e := Choice.released m active off
    have e' := e
    unfold Released at e'
    rw [h.1 _ le_rfl] at e'
    exact (silence e' bound n (by omega) u).trans (silence e bound n (by omega) u).symm
  refine ⟨rest,?_⟩
  cases r with
  | plain => trivial
  | muted i o z =>
    have p : s+i<s+(Choice.muted i o z).shape.finalBit := by
      simp [Choice.shape,Run.finalBit]
    exact ⟨m.2.1,m.2.2.1,(h.1 _ p.le).symm.trans m.2.2.2.1,
      (h.2 _ p).symm.trans m.2.2.2.2⟩
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u}
    {w : Path} {S T : Finset X} {M : ℚ} {g : Status} {r : Choice}
def shelf (p : X → Path) (key : X → Fin u) (w : Path) (S A : Finset X)
    (b : ℕ) (M : ℚ) (g : Status) : Prop :=
  S ⊆ A ∧ (∀ x∈S,(p x).site (4*b)=w.site (4*b) ↔ g.live=true) ∧
  ∃ c ≤ b,(g.live=true → c=b) ∧ History p key w A c M g

variable {A : Finset X}
theorem shelf.active (e : shelf p key w S A b M g) (sub : T ⊆ A)
    (test : ∀ x∈T,(p x).site (4*b)=w.site (4*b) ↔ g.live=true) :
    History p key w T b M g := by
  obtain ⟨_,_,c,l,h,z⟩ := e
  refine ⟨test,?_⟩
  cases g with
  | centered =>
    have eq := h rfl
    subst c
    exact sparseMono p z.2 sub le_rfl
  | pending => exact ⟨sparseMono p z.2.1 sub le_rfl,fun x hx => z.2.2 x (sub hx)⟩
  | released a i rad mark =>
    obtain ⟨f,g,k,m,t,v⟩ := z.2
    exact ⟨sparseMono p f sub le_rfl,lt_of_lt_of_le g l,k,m,fun x hx => t _ (sub hx),
      fun x hx y hy => v _ (sub hx) _ (sub hy)⟩

theorem shelf.exact (e : shelf p key w S A b M g) : History p key w S b M g :=
  e.active e.1 e.2.1

def extend (p : X → Path) (w : Path) (A : Finset X) (b : ℕ) (r : Choice) :=
  if r.shape=.dark then A else A.filter (fun x => Choice.Matches (p x) w (4*b) r)

theorem shelf.advance (e : shelf p key w S A b M g)
    (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ x∈A,((p x).site 0).val<u) (hb : b<11)
    (sub : T⊆S) (ne : T.Nonempty)
    (fit : ∀ x∈T,Choice.Matches (p x) w (4*b) r)
    (mark : Bool) (ok : Available r.radius (r.shape.finalBit-1) mark) :
    shelf p key w T (extend p w A b r) (b+1)
      (M*cost g u b mark r) (g.after b r mark) := by
  obtain ⟨x,hx⟩ := ne
  have same := (current w b (fit x hx).1).1.symm.trans (e.2.1 x (sub hx))
  unfold extend
  split
  · rename_i h
    have r0 : r=.plain .dark := by cases r <;> simp [Choice.shape] at h ⊢;exact h
    subst r
    have no : g.live ≠ true := fun a => Bool.false_ne_true (same.mpr a)
    simp only [cost,Choice.shape,if_true,mul_one,Status.after]
    obtain ⟨c,hc,_,old⟩ := e.2.2
    exact ⟨sub.trans e.1,(idle e.exact sub (fun y hy => (fit y hy).1)).1,
      c,Nat.le_succ_of_le hc,fun h => (no h).elim,old⟩
  let U := A.filter (fun x => Choice.Matches (p x) w (4*b) r)
  have mt (y) (hy : y∈U) := (mem_filter.mp hy).2
  have u : T⊆U := fun y hy => mem_filter.mpr ⟨e.1 (sub hy),fit y hy⟩
  have old := e.active (show U⊆A from filter_subset _ _) (fun y hy =>
    (current w b (mt y hy).1).1.trans same)
  have hs := (Paired.advance hu hw (fun y hy => hp y (mem_filter.mp hy).1)
    hb old (Subset.refl U) ⟨x,u hx⟩ mt mark ok).2
  exact ⟨u,fun y hy => hs.1 y (u hy),b+1,le_rfl,fun _ => rfl,hs⟩
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u}
    {w : Path} {S A T : Finset X} {M : ℚ} {g : Status} {r : Choice}
def stop (b : ℕ) : Status → ℕ
  | .pending => 0
  | .centered => 4*b
  | .released c i .. => 4*c+i+1

def Closed (p : X → Path) (A : Finset X) (d : ℕ) :=
  ∀ x∈A,∀ y,Prefix d (p x) (p y) → y∈A

theorem shelf.depth (e : shelf p key w S A b M g) : stop b g ≤ 4*b := by
  obtain ⟨_,_,c,l,_,z⟩ := e
  cases g with
  | centered => exact le_rfl
  | pending => exact Nat.zero_le _
  | released a i rad tag =>
    have h := z.2.2.1
    have m := z.2.2.2.1
    simp only [stop]
    omega

theorem shelf.span (e : shelf p key w S A b M g) (old : Closed p A (stop b g))
    (sub : T⊆S) (ne : T.Nonempty) (fit : ∀ x∈T,Choice.Matches (p x) w (4*b) r)
    (mark : Bool) :
    Closed p (extend p w A b r) (stop (b+1) (g.after b r mark)) := by
  obtain ⟨x,hx⟩ := ne
  have v := Choice.valid (fit x hx)
  by_cases h : r.shape=.dark
  · have t := (current w b (fit x hx).1).1.symm.trans (e.2.1 x (sub hx))
    rw [←Choice.outset (fit x hx),h] at t
    have o : g.live ≠ true := fun a => Bool.false_ne_true (t.mpr a)
    rw [extend,if_pos h,Status.after,if_pos h]
    cases g <;> first | exact old | contradiction
  have new : stop (b+1) (g.after b r mark)=4*b+r.shape.finalBit := by
    rw [Status.after,if_neg h]
    have d := Run.span v h
    split
    · rename_i a
      rw [(liveStop v a).1,stop]
      omega
    rw [stop]
    omega
  rw [new,extend,if_neg h]
  intro a m y z
  obtain ⟨ha,hf⟩ := mem_filter.mp m
  have d := e.depth
  exact mem_filter.mpr ⟨old _ ha y ⟨fun t h => z.1 t (by omega),
    fun t h => z.2 t (by omega)⟩,sameRun hf z⟩
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u}
    {w : Path} {S A T : Finset X} {M : ℚ} {g : Status} {r : Choice}

structure Package (p : X → Path) (key : X → Fin u) (w : Path) (S A : Finset X)
    (b : ℕ) (M : ℚ) (g : Status) : Prop where
  carry : shelf p key w S A b M g
  stable : Closed p A (stop b g)
  untouched : g=.pending → ∀ x, (p x).site 0 ≠ w.site 0 → x∈A
  width : ∀ x∈A,((p x).site 0).val < u

theorem Package.progress (e : Package p key w S A b M g)
    (hu : Width u) (hw : (w.site 0).val < u)
    (hb : b<11) (sub : T⊆S) (ne : T.Nonempty)
    (fit : ∀ x∈T,Choice.Matches (p x) w (4*b) r)
    (mark : Bool) (ok : Available r.radius (r.shape.finalBit-1) mark) :
    Package p key w T (extend p w A b r) (b+1)
      (M*cost g u b mark r) (g.after b r mark) := by
  refine ⟨e.carry.advance hu hw e.width hb sub ne fit mark ok,
    e.carry.span e.stable sub ne fit mark,?_,?_⟩
  · rw [Status.after,extend]
    split
    · exact e.untouched
    split <;> intro h <;> contradiction
  intro x h
  apply e.width
  unfold extend at h
  split at h
  · exact h
  exact (mem_filter.mp h).1

variable {H : Type} [Fintype H] [DecidableEq H] {k : Fin 3}
theorem root (z : Core k) (K : Finset H) (j : H) :
    Package (routeOf k) Prod.fst (routeOf k z)
      (rootSet (routeOf k) (routeOf k z) K j) (rootSet (routeOf k) (routeOf k z) K j)
      0 (rootMass (Event.width k) K j) (rootGroup K j) := by
  have h := rootHistory _ _ (routeOf k z) (widthOK k) (canonical k) K j
  refine ⟨⟨Subset.refl _,h.1,0,le_rfl,fun _ => rfl,h⟩,?_,?_,?_⟩
  · intro x m y p
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [←p.1 0 (Nat.zero_le _)]
    exact (mem_filter.mp m).2
  · intro e x g
    have hn : j∉K := by intro q;simp [rootGroup,q] at e
    simp [rootSet,g,hn]
  intro x _
  rw [(canonical k).1]
  exact x.1.isLt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
