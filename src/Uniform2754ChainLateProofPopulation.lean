import Uniform2754ChainLateProofFullTransfer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

structure Population (k : Fin 3) (n j : ℕ) (x : Ticket) where
  H : Fin n → Ticket → Prop
  R : Finset (Fin n)
  U : Finset (Fin n)
  C : Finset (Fin n)
  disjoint : Disjoint U R
  separate : Disjoint C (R ∪ U)
  all : ∀ a, a ∈ R ∪ U ∪ C
  r : Fin n → ℕ
  d : Fin n → ℤ
  inner : Fin n
  valid : ∀ a ∈ R, 1 ≤ r a ∧ r a ≤ j+1 ∧ -4 ≤ d a ∧ d a ≤ 4
  site : ∀ a ∈ R, ∀ y, H a y → (releaseFrame (Event.path k x) j (r a)).atSite 0
     ((Event.path k y).site (r a)) (d a)
  unique : ∀ a ∈ R, r a=j+1 → d a=1 → a=inner
  stable : ∀ a ∈ R, Exposed k (r a) (H a)
  untouched : ∀ a ∈ U, H a = (fun y => Event.owner k y ≠ Event.owner k x)
  center : ∀ a ∈ C, ∀ y, H a y → (Event.path k y).site (j+1)=(Event.path k x).site (j+1)
  stay : ∀ a ∈ C, Exposed k (j+1) (H a)

variable {n j h : ℕ} {k : Fin 3} {x : Ticket} (v : Population k n j x)
def Population.base := datedRate j v.U v.C v.r v.d
def Population.unit (a : Fin n) := v.base a * (degreeScale k.val (j+1)/2048)

theorem Population.upper {b : Bucket n} {xs : List (Cover.Mark (Fin n))}
    (hh : h ≤ 11) (last : j+h ≤ 46) (hb : history v.H b) (e : realization k x j h b xs)
    (ys : List (Cover.Mark (Fin n))) (sub : ∀ y ∈ ys, y ∈ xs) :
    probability (fun a => history v.H a ∧ shape k (Event.path k x) j ys a) ≤
      probability (history v.H) * sizeFactor xs.length * ∏ a ∈ owners ys, v.unit a := by
  let T := owners ys
  have eq : T = (v.R ∩ T) ∪ (v.U ∩ T) ∪ (v.C ∩ T) := by
    ext a
    have m := v.all a
    simp only [mem_inter,mem_union] at m ⊢
    tauto
  apply descriptionCost (k:=k) (x:=x) (rates:=v.base)
  refine ⟨v.R ∩ T,v.U ∩ T,v.C ∩ T,heads ys,v.r,v.d,v.inner,h,Event.tapes k b,xs,rfl,e,hh,
    eq,v.disjoint.mono inter_subset_left inter_subset_left,
    v.separate.mono inter_subset_left (union_subset_union inter_subset_left inter_subset_left),
    ?_,?_,fun a ha => v.valid a (mem_inter.mp ha).1,
    fun a ha => v.site a (mem_inter.mp ha).1 _ (hb a),
    fun a ha => v.unique a (mem_inter.mp ha).1,?_,
    fun a ha => v.untouched a (mem_inter.mp ha).1,
    fun a ha => v.center a (mem_inter.mp ha).1,?_,?_,?_⟩
  · rw [←eq]
    exact fun a ha => ⟨sub _ (headSpec a ha).1,(headSpec a ha).2.1⟩
  · rw [←eq]
    intro a ha
    have m : (heads ys a).i < h :=
      (Cover.Band.Trail.after _ e _ (sub _ (headSpec a ha).1)).1.1
    omega
  · intro a ha
    have g := (mem_inter.mp ha).1
    exact ⟨(v.valid a g).2.1.trans (Nat.le_add_right _ _),v.stable a g⟩
  · exact fun a ha => ⟨Nat.le_add_right _ _,v.stay a (mem_inter.mp ha).1⟩
  · intro b' z
    refine ⟨z.1,fun a ha => ?_⟩
    have m := z.2 _ (headSpec a ha).1
    rw [(headSpec a ha).2.1] at m
    exact m
  · intro a ha
    simp [datedRate,Population.base,T,ha]
#print axioms Population.upper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
