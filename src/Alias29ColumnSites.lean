import Alias29ColumnOracle
namespace Alias29.Shortage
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

def Site.ok (x : Site) := 1 ≤ x.k ∧ x.k ≤ 8 ∧ x.i < 4096 ∧ x.n < 12

def up : Nat → Nat → Nat
  | 0, i => i
  | h+1, i => up h i / 2

def Within (k i : Nat) (x : Site) := x.ok ∧ x.k ≤ k ∧ up (k-x.k) x.i = i
def Fits : Shp → Nat → Nat → Bool
  | tip r,k,i => 1 ≤ k && i < 4096 && r ≤ 12
  | join _ _ l r,k,i => 1 ≤ k && i < 4096 &&
      Fits l (k-1) (2*i) && Fits r (k-1) (2*i+1)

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

theorem here_ok (s : Shp) (k i : Nat) (u : k ≤ 8) (h : Fits s k i = true) :
    Function.Injective (here v s k i) ∧
    ∀ x, Within k i (here v s k i x) ∧ (here v s k i x).k = k := by
  cases s with
  | tip r =>
    simp only [Fits,Bool.and_eq_true,decide_eq_true_eq] at h
    constructor
    · intro a b e
      exact Fin.ext (congrArg Site.n e)
    · intro a
      have ha : a.val < r := a.isLt
      simp only [Within,Site.ok,here,Nat.sub_self,up]
      exact ⟨⟨⟨by omega,by omega,by omega,by omega⟩,le_rfl,trivial⟩,trivial⟩
  | join b n l r =>
    simp only [Fits,Bool.and_eq_true,decide_eq_true_eq] at h
    constructor
    · intro a b e
      exact Prod.ext (congrArg Site.a e) (congrArg Site.b e)
    · intro a
      simp only [Within,Site.ok,here,Nat.sub_self,up]
      exact ⟨⟨⟨by omega,by omega,by omega,by decide⟩,le_rfl,trivial⟩,trivial⟩

theorem split_inj {A B C : Type} {f : A → C} {g : B → C} (a : Function.Injective f)
    (b : Function.Injective g) (ne : ∀ x y, f x ≠ g y) : Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (a h)
  · exact (ne x y h).elim
  · exact (ne y x h.symm).elim
  · exact congrArg Sum.inr (b h)

theorem part_ok (s : Shp) (k i : Nat) (u : k ≤ 8) (h : Fits s k i = true)
    (f : Address s → Site) (hf : Function.Injective f ∧ ∀ x, Within k i (f x) ∧ (f x).k < k) :
    Function.Injective (part v s k i f) ∧ ∀ x, Within k i (part v s k i f x) := by
  obtain ⟨hin,hw⟩ := here_ok v s k i u h
  constructor
  · refine split_inj hf.1 hin ?_
    intro x y e
    exact (ne_of_lt (hf.2 x).2) ((congrArg Site.k e).trans (hw y).2)
  · rintro (x|x)
    · exact (hf.2 x).1
    · exact (hw x).1

theorem climb {k i j : Nat} (p : 0 < k) (e : j/2 = i) (x : Site) (h : Within (k-1) j x) :
    Within k i x ∧ x.k < k := by
  obtain ⟨ok,hk,hi⟩ := h
  refine ⟨⟨ok,by omega,?_⟩,by omega⟩
  rw [show k-x.k = (k-1-x.k)+1 by omega,up,hi,e]

theorem below_ok (s : Shp) (k i : Nat) (u : k ≤ 9) (h : Fits s k i = true) :
    Function.Injective (below v s k i) ∧
    ∀ x, Within k i (below v s k i x) ∧ (below v s k i x).k < k := by
  induction s generalizing k i with
  | tip r => exact ⟨fun x => Empty.elim x, fun x => Empty.elim x⟩
  | join b n l r ih jh =>
    simp only [Fits,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨il,wl⟩ := part_ok v l _ _ (by omega) h.1.2 _ (ih _ _ (by omega) h.1.2)
    obtain ⟨ir,wr⟩ := part_ok v r _ _ (by omega) h.2 _ (jh _ _ (by omega) h.2)
    rw [below]
    constructor
    · refine split_inj il ir ?_
      intro x y e
      have m := (wl x).2.2
      rw [e,(wr y).2.2] at m
      omega
    · rintro (x|y)
      · exact climb h.1.1.1 (by omega) _ (wl x)
      · exact climb h.1.1.1 (by omega) _ (wr y)

theorem fits3 : Fits (tr 3) 9 0 = true := by decide +kernel
#print axioms below_ok
end
end Alias29.Shortage
