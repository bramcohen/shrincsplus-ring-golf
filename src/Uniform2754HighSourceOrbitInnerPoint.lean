import Uniform2754HighSourceOrbitBlockQuota
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.InnerQuota
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
section
variable {H : Type} {p : Tapes H} {f : FrameOf} {q z t : ℕ} {a : H}
def slice := Ico (512:ℤ) 768

def assigned (f : FrameOf) (p : Tapes H) (t : ℕ) (a : H) (y : ℤ) :=
  ∃ i < 10, ∃ x, f.marker p t i x a ∧ FrameOf.covers i x 10 y

def share (f : FrameOf) (p : Tapes H) (t : ℕ) (a : H) :=
  slice.filter (assigned f p t a)
def unpaid (f : FrameOf) (p : Tapes H) (t : ℕ) :=
  slice.filter fun y => ¬ f.blocked p t 10 y

variable [Fintype H]

theorem cover : 256 ≤ (unpaid f p t).card + ∑ a,(share f p t a).card := by
  have h : slice ⊆ unpaid f p t ∪ univ.biUnion (share f p t) := by
    intro y hy
    by_cases e : f.blocked p t 10 y
    · obtain ⟨i,l,x,a,m,c⟩ := e
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hy,i,l,x,m,c⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hy,e⟩)
  rw [show 256=slice.card by rw [slice,Int.card_Ico];rfl]
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem missing (j : Joined p (46-t) t f.site) (v : ¬Visited p t f.site) (time : t ≤ 35)
    (hq : Fintype.card H ≤ q) (check : valid q z) :
    (unpaid f p t).card ≤ residual q z t 10 256 := by
  rw [residual,if_neg (by omega)]
  apply vacancies (f:=f) (p:=p) (t:=t) (h:=10) (l:=512) (w:=256) hq check (by omega) (by omega)
    (by decide) (unpaid f p t) (by unfold unpaid; exact filter_subset _ _)
  intro y hy
  obtain ⟨r,h⟩ := mem_filter.mp hy
  obtain ⟨m,n⟩ := mem_Ico.mp r
  exact (FrameOf.frontier f p t j v 10 (by omega) y (by omega)
    (n.trans_le (by decide : (768:ℤ) ≤ size 10))).resolve_left h

def credit (f : FrameOf) (p : Tapes H) (t : ℕ) (a : H) := (share f p t a).card-4
theorem demand (j : Joined p (46-t) t f.site) (v : ¬Visited p t f.site) (time : t ≤ 35)
    (hq : Fintype.card H ≤ q) (check : valid q z) :
    256-residual q z t 10 256-4*q ≤ ∑ a,credit f p t a := by
  have h := cover (f:=f) (p:=p) (t:=t)
  have m := missing j v time hq check
  have d := sum_le_sum (s:=(univ : Finset H)) (fun a _ =>
    show (share f p t a).card ≤ 4+credit f p t a by unfold credit;omega)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at d
  omega
#print axioms demand
end

variable {H : Type} {p : Tapes H} {f : FrameOf} {q z t : ℕ} {a : H}
def amount (i : ℕ) (x : ℤ) :=
  let d := size (10-i-1)
  (min 768 ((2*x+1)*d) - max 512 ((2*x-1)*d)).toNat

theorem measured {i : ℕ} {x : ℤ} (m : f.marker p t i x a) (hi : i<10) :
    (share f p t a).card = amount i x := by
  let d := size (10-i-1)
  have e : share f p t a =
      Ico (max 512 ((2*x-1)*d)) (min 768 ((2*x+1)*d)) := by
    ext y
    rw [mem_Ico,max_le_iff,lt_min_iff,share,mem_filter,slice,mem_Ico]
    constructor
    · rintro ⟨⟨b,c⟩,j,l,u,n,k⟩
      obtain ⟨rfl,rfl⟩ := FrameOf.oneMark m n (by omega) (by omega)
      exact ⟨⟨b,k.1⟩,c,k.2⟩
    rintro ⟨⟨b,c⟩,g,k⟩
    exact ⟨⟨b,g⟩,i,hi,x,m,c,k⟩
  rw [e,Int.card_Ico]
  rfl

theorem bound {i : ℕ} {x : ℤ} (h : i<10) : amount i x ≤ 2^(10-i) := by
  unfold amount
  dsimp only
  conv_rhs => rw [show 10-i=(10-i-1)+1 by omega,pow_succ]
  change _ ≤ (2:ℕ)^(10-i-1)*2
  have e : ((2*x+1)*size (10-i-1)) - ((2*x-1)*size (10-i-1)) =
      size (10-i-1)*2 := by ring
  have t : size (10-i-1) = ((2:ℕ)^(10-i-1):ℤ) := by simp [size]
  omega

theorem point (h : 0 < credit f p t a) :
    ∃ i ≤ 7,∃ x,f.marker p t i x a ∧
      credit f p t a = amount i x-4 ∧ (x < size i ∨ (i=0 ∧ x=1)) := by
  have pos : 0 < (share f p t a).card := by unfold credit at h;omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  obtain ⟨hy,i,hi,x,m,c⟩ := mem_filter.mp hy
  have b := bound (x:=x) hi
  have eq : credit f p t a=amount i x-4 := by rw [credit,measured m hi]
  have small : i ≤ 7 := by
    by_contra bad
    have l : 2^(10-i) ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨i,small,x,m,eq,?_⟩
  by_cases g : x < size i
  · exact Or.inl g
  have e := le_antisymm m.2.1 (le_of_not_gt g)
  subst x
  obtain ⟨_,hi'⟩ := mem_Ico.mp hy
  have l := c.1
  interval_cases i <;> norm_num [size] at l ⊢ <;> omega
#print axioms point
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.InnerQuota
