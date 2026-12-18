import Alias29ContactsPairCutCombine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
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
#print axioms shelf.advance
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
