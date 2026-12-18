import Uniform2754HighSourceOrbitQuiet
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000

structure Slice (S : Finset Ticket) (B : Ticket → ℕ) (hit : Test) where
  a : ℤ
  L : ℕ
  D : ℕ
  rate : ℕ
  s : ℕ
  m : ℕ
  u : ℤ
  idx : Ticket → ℕ
  tag : Ticket → ℕ
  pricing : ∀ x ∈ S,B x=rate
  pow : L*D*rate=2^s
  pos : 0<rate
  sep : 1 ≤ a ∨ a+L ≤ 0
  left : 1 - (L:ℤ)*rate ≤ a
  right : a+L ≤ (L:ℤ)*rate
  p : cone D u
  count : S.card=L*D*m
  rangeIdx : ∀ x ∈ S,idx x<L*D
  rangeTag : ∀ x ∈ S,tag x < m
  inj : Set.InjOn (fun x => (idx x,tag x)) S
  site : ∀ x ∈ S,hit x → Geometry.same (a*D+idx x) u

theorem Slice.sumBound {S : Finset Ticket} {B : Ticket → ℕ} {hit : Test} (h : Slice S B hit) :
    (∑ a ∈ S,Masks.ind (hit a)) ≤ ∑ a ∈ S,(B a:ℚ)/2048 := by
  have r := activeSite S h.a h.L h.rate h.D h.s h.m h.pow h.pos h.sep h.left h.right h.p
    h.count h.idx h.tag h.rangeIdx h.rangeTag h.inj hit h.site
  have l : (∑ a ∈ S,Masks.ind (hit a)) = ((S.filter hit).card:ℚ) := by
    simp [Masks.ind]
  rw [l,sum_congr rfl (fun x hx => show (B x:ℚ)/2048=(h.rate:ℚ)/2048 by rw [h.pricing x hx]),
    sum_const,nsmul_eq_mul,←mul_div_assoc,le_div_iff₀ (by norm_num)]
  exact_mod_cast r

theorem sliceCover (S : Finset Ticket) (B : Ticket → ℕ) (hit : Test) (cls : Ticket → ℕ)
    (slices : ∀ j ∈ S.image cls,Slice (S.filter fun x => cls x=j) B hit) :
    (∑ a ∈ S,Masks.ind (hit a)) ≤ ∑ a ∈ S,(B a:ℚ)/2048 := by
  have d : ∀ a ∈ S,cls a ∈ S.image cls := fun a m => mem_image_of_mem _ m
  rw [←sum_fiberwise_of_maps_to d,←sum_fiberwise_of_maps_to d]
  exact sum_le_sum fun j h => (slices j h).sumBound

variable (k : Fin 3) (i : ℕ) (y : Ticket) (B : Ticket → ℕ)

def survivor (x : Ticket) := (Event.path k x).site 8 = (Event.path k y).site 8
def live (key : Key i) := univ.filter fun x : Ticket =>
  signature k i y x=key ∧ ¬survivor k y x ∧ ¬quiet k i y x
def charge (x : Ticket) :=
  silentFee (quiet k i y) x + if ¬survivor k y x ∧ ¬quiet k i y x then (B x:ℚ)/2048 else 0

theorem chargeBound (key : Key i) (t : ℕ) (lo : 8 ≤ t) (hi : t≤44) (u : Site)
    (cls : Ticket → ℕ) (slices : ∀ j ∈ (live k i y key).image cls,
      Slice ((live k i y key).filter fun x => cls x=j) B (fun x => (Event.path k x).site t=u)) :
    (∑ x : Ticket,if signature k i y x=key then
      Masks.ind (¬survivor k y x ∧ (Event.path k x).site t=u) else 0) ≤
    ∑ x : Ticket,if signature k i y x=key then no (survivor k y) x * charge k i y B x else 0 := by
  have q := silentSite k i y t lo hi u key
  have h := sliceCover (live k i y key) B (fun x => (Event.path k x).site t=u) cls slices
  unfold live at h
  rw [sum_filter,sum_filter] at h
  have b := add_le_add q h
  rw [←sum_add_distrib,←sum_add_distrib] at b
  refine le_trans (le_of_eq ?_) (le_trans b (le_of_eq ?_))
  · apply sum_congr rfl
    intro x _
    by_cases w : quiet k i y x
    · have g : ¬survivor k y x := w.2.1
      simp [w,g]
    by_cases z : survivor k y x <;> by_cases e : signature k i y x=key <;> simp [w,Masks.ind,z,e]
  apply sum_congr rfl
  intro x _
  by_cases w : quiet k i y x
  · have g : ¬survivor k y x := w.2.1
    simp [charge,no,Masks.ind,w,g]
  by_cases z : survivor k y x <;> by_cases e : signature k i y x=key <;> simp [charge,silentFee,no,Masks.ind,w,z,e]
#print axioms chargeBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
