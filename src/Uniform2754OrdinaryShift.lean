import Uniform2754OrdinaryTwoFees
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
open Contacts Contacts.Wave Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {t q z : ℕ} {a : H}

def assigned (f : FrameOf) (p : Tapes H) (t : ℕ) (a : H) (y : ℤ) : Prop :=
  ∃ i < 10, ∃ x, f.marker p t i x a ∧ FrameOf.covers i x 10 y

def strip (f : FrameOf) (p : Tapes H) (t : ℕ) (a : H) :=
  (Ico (512:ℤ) 768).filter (assigned f p t a)

def fee (i : ℕ) (x : ℤ) :=
  let d := size (10-i-1)
  (min 768 ((2*x+1)*d) - max 512 ((2*x-1)*d)).toNat

theorem count {i : ℕ} {x : ℤ} (m : f.marker p t i x a) (hi : i < 10) :
    (strip f p t a).card = fee i x := by
  let d := size (10-i-1)
  have e : strip f p t a =
      Ico (max 512 ((2*x-1)*d)) (min 768 ((2*x+1)*d)) := by
    ext y
    rw [mem_Ico,max_le_iff,lt_min_iff,strip,mem_filter,mem_Ico,assigned]
    constructor
    · rintro ⟨⟨b,c⟩,j,l,u,n,k⟩
      obtain ⟨rfl,rfl⟩ := FrameOf.oneMark m n (by omega) (by omega)
      exact ⟨⟨b,k.1⟩,c,k.2⟩
    rintro ⟨⟨b,c⟩,g,k⟩
    exact ⟨⟨b,g⟩,i,hi,x,m,c,k⟩
  rw [e,Int.card_Ico]
  rfl

theorem stripQuota (j : Joined p (46-t) t f.site) (v : ¬Visited p t f.site)
    (ht : 29 ≤ t) (he : t ≤ 36) (hq : Fintype.card H ≤ q) (ok : Wave.valid q z) :
    256-Wave.window q z (36-t) 256-q*2 ≤ ∑ a, ((strip f p t a).card-2) := by
  let D := (Ico (512:ℤ) 768).filter fun y => ¬f.blocked p t 10 y
  have hole (y : ℤ) (hy : y ∈ D) : f.openSite p t (46-t) 10 y := by
    obtain ⟨h,e⟩ := mem_filter.mp hy
    obtain ⟨l,r⟩ := mem_Ico.mp h
    exact (FrameOf.frontier f p t j v 10 (by omega) y (by omega)
      (by change y < 1024;omega)).resolve_left e
  have h : D.card ≤ Wave.window q z (46-(t+10)) 256 :=
    vacancies (f:=f) (p:=p) (t:=t) (h:=10) (l:=512) hq ok (by omega)
      (by omega) (by decide) D (filter_subset _ _) hole
  rw [show 46-(t+10)=36-t by omega] at h
  have sub : Ico (512:ℤ) 768 ⊆ D ∪ univ.biUnion (strip f p t) := by
    intro y hy
    by_cases b : f.blocked p t 10 y
    · obtain ⟨i,d,x,a,m,c⟩ := b
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hy,i,d,x,m,c⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hy,b⟩)
  have u := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [Int.card_Ico] at u
  change 256 ≤ D.card + ∑ a, (strip f p t a).card at u
  have b := sum_le_sum (s:=(univ : Finset H)) (fun a _ =>
    show (strip f p t a).card ≤ 2+((strip f p t a).card-2) by omega)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at b
  omega

theorem noDuplicate (yes : ∃ a, f.marker p t 0 0 a)
    (bad : ¬∀ b, ∃ j, Pair (p.pos j t) (step f.site b))
    (paid : 0 < (strip f p t a).card-2) :
    ∃ i, 1 ≤ i ∧ i ≤ 8 ∧ ∃ x, f.marker p t i x a ∧ 0 < x ∧ x < size i ∧
      (strip f p t a).card = fee i x := by
  have sub : strip f p t a ⊆ allot f p t 10 768 a := by
    intro y hy
    obtain ⟨h,r⟩ := mem_filter.mp hy
    obtain ⟨l,u⟩ := mem_Ico.mp h
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,u⟩,r⟩
  have hh : 0 < pts f p t 768 a := lt_of_lt_of_le paid (Nat.sub_le_sub_right (card_le_card sub) 2)
  obtain ⟨_,i,hi,x,m,b,_⟩ := wide yes bad hh
  have e := count m (by omega)
  have lo := m.1
  have pos : 0 < x := by
    by_contra ne
    have eq : x=0 := by omega
    rw [e,eq] at paid
    interval_cases i <;> exact absurd paid (by decide)
  exact ⟨i,by by_contra! h; have : i=0 := by omega
              rw [this] at b; change x < 1 at b;omega,hi,x,m,pos,b,e⟩
#print axioms noDuplicate
#print axioms stripQuota
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
