import Alias29ColumnOracle
namespace Alias29.Shortage.Keys.Family
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
noncomputable section
structure Site where
  k : Nat
  i : Nat
  n : Nat
  a : Node
  b : Node

def Site.ok (f : Bool) (x : Site) := 1 ≤ x.k ∧ x.k ≤ 10 ∧ x.i < 4096 ∧
    x.n < (if f then 512 else 12) ∧ (f = true → x.k > 1 → x.n = 0)
variable (f : Bool)

def up : Nat → Nat → Nat
  | 0, i => i
  | h+1, i => up h i / 2

def Within (f : Bool) (k i : Nat) (x : Site) := x.ok f ∧ x.k ≤ k ∧ up (k-x.k) x.i = i
def Fits (f : Bool) : Shp → Nat → Nat → Bool
  | tip r,k,i => 1 ≤ k && i < 4096 && r ≤ (if f then 512 else 12) && (f == false || k == 1)
  | join _ _ l r,k,i => 1 ≤ k && i < 4096 &&
      Fits f l (k-1) (2*i) && Fits f r (k-1) (2*i+1)

abbrev Leaves := Nat → Nat → Node × Node
variable (v : Leaves)
def here : ∀ (s : Shp) (_ _ : Nat), Inp Node s → Site
  | tip _,k,i,n => ⟨k,i,n.val,(v k i).1,(v k i).2⟩
  | join _ _ _ _,k,i,p => ⟨k,i,0,p.1,p.2⟩
def part (s : Shp) (k i : Nat) (f : Address s → Site) : Address s ⊕ Inp Node s → Site :=
  Sum.elim f (here v s k i)
def below : ∀ (s : Shp) (_ _ : Nat), Address s → Site
  | tip _,_,_ => Empty.elim
  | join _ _ l r,k,i =>
    Sum.elim (part v l (k-1) (2*i) (below l (k-1) (2*i)))
      (part v r (k-1) (2*i+1) (below r (k-1) (2*i+1)))

theorem here_ok (s : Shp) (k i : Nat) (u : k ≤ 10) (h : Fits f s k i = true) :
    Function.Injective (here v s k i) ∧
    ∀ x, Within f k i (here v s k i x) ∧ (here v s k i x).k = k := by
  cases s with
  | tip r =>
    simp only [Fits,Bool.and_eq_true,decide_eq_true_eq] at h
    constructor
    · intro a b e
      exact Fin.ext (congrArg Site.n e)
    · intro a
      have ha : a.val < r := a.isLt
      simp only [Within,Site.ok,here,Nat.sub_self,up]
      exact ⟨⟨⟨by omega,by omega,by omega,by omega,by intro ef;subst f;simp at h;omega⟩,le_rfl,trivial⟩,trivial⟩
  | join b n l r =>
    simp only [Fits,Bool.and_eq_true,decide_eq_true_eq] at h
    constructor
    · intro a b e
      exact Prod.ext (congrArg Site.a e) (congrArg Site.b e)
    · intro a
      simp only [Within,Site.ok,here,Nat.sub_self,up]
      exact ⟨⟨⟨by omega,by omega,by omega,by cases f <;> decide,by simp⟩,le_rfl,trivial⟩,trivial⟩

theorem split_inj {A B C : Type} {f : A → C} {g : B → C} (a : Function.Injective f)
    (b : Function.Injective g) (ne : ∀ x y, f x ≠ g y) : Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (a h)
  · exact (ne x y h).elim
  · exact (ne y x h.symm).elim
  · exact congrArg Sum.inr (b h)

theorem part_ok (s : Shp) (k i : Nat) (u : k ≤ 10) (h : Fits f s k i = true)
    (j : Address s → Site) (hf : Function.Injective j ∧ ∀ x, Within f k i (j x) ∧ (j x).k < k) :
    Function.Injective (part v s k i j) ∧ ∀ x, Within f k i (part v s k i j x) := by
  obtain ⟨hin,hw⟩ := here_ok f v s k i u h
  constructor
  · refine split_inj hf.1 hin ?_
    intro x y e
    exact (ne_of_lt (hf.2 x).2) ((congrArg Site.k e).trans (hw y).2)
  · rintro (x|x)
    · exact (hf.2 x).1
    · exact (hw x).1

theorem climb {k i j : Nat} (p : 0 < k) (e : j/2 = i) (x : Site) (h : Within f (k-1) j x) :
    Within f k i x ∧ x.k < k := by
  obtain ⟨ok,hk,hi⟩ := h
  refine ⟨⟨ok,by omega,?_⟩,by omega⟩
  rw [show k-x.k = (k-1-x.k)+1 by omega,up,hi,e]

theorem below_ok (s : Shp) (k i : Nat) (u : k ≤ 11) (h : Fits f s k i = true) :
    Function.Injective (below v s k i) ∧
    ∀ x, Within f k i (below v s k i x) ∧ (below v s k i x).k < k := by
  induction s generalizing k i with
  | tip r => exact ⟨fun x => Empty.elim x, fun x => Empty.elim x⟩
  | join b n l r ih jh =>
    simp only [Fits,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨il,wl⟩ := part_ok f v l _ _ (by omega) h.1.2 _ (ih _ _ (by omega) h.1.2)
    obtain ⟨ir,wr⟩ := part_ok f v r _ _ (by omega) h.2 _ (jh _ _ (by omega) h.2)
    rw [below]
    constructor
    · refine split_inj il ir ?_
      intro x y e
      have m := (wl x).2.2
      rw [e,(wr y).2.2] at m
      omega
    · rintro (x|y)
      · exact climb f h.1.1.1 (by omega) _ (wl x)
      · exact climb f h.1.1.1 (by omega) _ (wr y)

theorem full (s : Shp) (k i : Nat) (u : k ≤ 10) (h : Fits f s k i = true) :
    Function.Injective (part v s k i (below v s k i)) ∧
    ∀ x, (part v s k i (below v s k i) x).ok f := by
  have p := part_ok f v s k i u h _ (below_ok f v s k i (by omega) h)
  exact ⟨p.1, fun x => (p.2 x).1⟩
#print axioms full
end
end Alias29.Shortage.Keys.Family
