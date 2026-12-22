import Uniform2754CompleteFirstUse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.FirstUse
open PhysicalRanks Paired Wide.Repair.Hybrid

variable {S D : Finset Seed} {M : ℚ} {t age spent b : ℕ} {l : Lane}

/-- Earliest date inherited across a prefix of idle blocks. -/
structure Window (s : ℕ) (l : Lane) (b : ℕ) (p : Lane) : Prop where
  order : s ≤ b
  quiet : l ≠ .centered
  empty : l = .none ↔ p = .none
  first : l = .a → s = b ∧ p = .a
  lower : earliest s l ≤ earliest b p

theorem start (h : l ≠ .centered) : Window s l s l :=
  ⟨le_rfl,h,Iff.rfl,fun q => ⟨rfl,q⟩,le_rfl⟩

theorem Window.idle {p : Lane} (h : Window s l b (Operation.idle.advances (decide (b=32)) p))
    (stop : b+4 ≤ 36) (ok : p ≠ .centered) : Window s l (b+4) p := by
  obtain ⟨lo,q,none,first,lower⟩ := h
  refine ⟨by omega,q,none.trans ?_,?_,lower.trans ?_⟩
  · cases p <;> simp_all [Operation.advances]
    split <;> simp
  · intro e
    have bad := (first e).2
    cases p <;> simp [Operation.advances] at bad
    split at bad <;> contradiction
  by_cases e : b=32 <;> cases p <;> simp [Operation.advances,earliest,e]
  split_ifs <;> omega

theorem direct (e : Entry play w S t age spent M)
    (pos : 0 < t) (lo : t ≤ s) (hi : s ≤ t+3) (win : Window s l b .a)
    {R : Run} (key : (R.atSlot 0).central=false)
    (stop : b+4≤36) (v : R.valid) (nz : R≠.dark) (sub : D ⊆ S)
    (real : ∀ x∈D,Models (play x) w b R) :
    ready w (b+4) D (.ordinary (Credit.done b R (M * tariff t age spent s l))) := by
  have toll : R.toll=1 := by
    cases R <;> simp [Run.atSlot,Run.toll,Reentry.Event.central] at key nz ⊢
    split_ifs at key
    simp at key
    omega
  obtain ⟨_,_,_⟩ := Run.span v nz
  have le := win.order
  have ret (x) (hx : x∈D) : laterSite (play x) w (t-1) (b+R.first) :=
    Or.inl ⟨by omega,usedAlias _ _ (Reentry.contact (real x hx) toll).1⟩
  intro U u
  apply afterDirect
  have m := fun x hx => real x (u hx)
  apply Credit.afterRun v nz stop m
  apply paidAt m nz v (by omega)
  by_cases first : l=.a
  · have eq := (win.first first).1
    have z := eq_empty_of_forall_notMem (s:=U) (fun x hx =>
      e.noEarly (sub (u hx)) hi (by omega : b+R.first ≤ s+4) (ret x (u hx)))
    intro V h _
    rw [z] at h
    rw [Finset.subset_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (sparseNonneg play e.mass) (nonneg _)
  exact e.point first win.quiet (fun h => Lane.noConfusion (win.empty.mp h))
    (win.lower.trans (Nat.le_add_right _ _)) (by omega) (u.trans sub)
    (fun x hx => (Reentry.contact (m x hx) toll).2) (fun x hx => Or.inl (ret x (u hx)))

theorem ticket (e : Entry play w S t age spent M)
    (pos : 0 < t) (lo : t ≤ s) (hi : s ≤ t+3) {u : Visit}
    (win : Window s l b (if u.now then .a else .b))
    (block : u.block=b) (sub : D ⊆ S) (real : ∀ x∈D,u.holds (play x) w) :
    ready w (b+4) D (.marked u (M * tariff t age spent s l)) := by
  have le := win.order
  have early := u.early
  have small := u.small
  have nn := mul_nonneg (sparseNonneg play e.mass) (nonneg (t:=t) (age:=age)
    (spent:=spent) (s:=s) l)
  intro U h
  refine ⟨by unfold Visit.date;omega,?_⟩
  apply store (s:=u.block) (d:=u.slot) u.small (fun v hv => real v (h hv))
  intro V j m jl ju vu group
  refine ⟨early,ju,nn,fun v hv => inGroup.hit (group v hv),?_⟩
  intro A av same
  rcases A.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · intro Y y _
    rw [Finset.subset_empty.mp y,card_empty,Nat.cast_zero,zero_mul]
    exact nn
  have inc := av.trans (vu.trans h)
  have active : l ≠ .none := by
    intro q
    have := win.empty.mp q
    split at this <;> contradiction
  have use : l ≠ .a := by
    intro q
    obtain ⟨eq,w⟩ := win.first q
    have now : u.now := by split at w <;> simp_all
    exact e.noEarlyTicket (sub (inc hv)) lo hi (block.trans eq.symm) (real v (inc hv)) now pos
  have date : earliest s l ≤ u.block+u.slot.val+1+j := by
    apply win.lower.trans
    split
    · simp [earliest,block]
      omega
    next delay =>
      unfold Visit.now at delay
      simp only [earliest]
      split <;> omega
  apply e.point use win.quiet active date (by omega) (inc.trans sub) (fun x hx => same x hx v hv)
  intro x hx
  obtain ⟨y,l,r,q⟩ := inGroup.hit (group x (av hx))
  have := size_pos j
  exact Or.inl (Or.inr (Or.inl ⟨_,j,y,by omega,rfl,by omega,l,by omega,q⟩))


theorem terminal (e : Entry play w S t age spent M)
    (win : Window s l 36 .b) (sub : D ⊆ S)
    (off : ∀ x∈D,(play x).site 36 ≠ w.site 36) :
    Flex.Input play w D .pending (fun b => if b then M * tariff t age spent s l else D.card) := by
  apply Distant.input _ le_rfl off
  intro V d y low high vd dest
  have lower : earliest s l ≤ 36 := win.lower
  have paid := e.paid
  have early := e.early
  have lim := e.range
  obtain ⟨x,hx⟩ := e.fixed
  have base := Partial.pin e.mass (vd.trans sub) (by omega : t+spent≤d) high
    (fun v hv => hx v (sub (vd hv))) dest
  apply sparseMono play base (Subset.refl _)
  have active : l ≠ .none := fun h => Lane.noConfusion (win.empty.mp h)
  have late : l ≠ .a := fun h => Lane.noConfusion (win.first h).2
  rw [tariff,if_neg active,if_neg (not_or.mpr ⟨late,win.quiet⟩)]
  exact mul_le_mul_of_nonneg_left (rate (by omega) (by omega)) (sparseNonneg play e.mass)

#print axioms terminal
#print axioms direct
#print axioms ticket

end Coins.Account.FirstUse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
