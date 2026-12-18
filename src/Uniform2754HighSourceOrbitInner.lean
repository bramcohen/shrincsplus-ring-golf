import Uniform2754HighSourceOrbitBlockQuota
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.InnerQuota
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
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
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.InnerQuota
