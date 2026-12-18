import Uniform2754OutsideTripleDestinationRepair
import Alias29ContactsEnvelope
import Alias29ContactsGuardLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts PhysicalRanks Contacts.Masks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

theorem moveBound (F : (H → End) → ℚ) (active : End → Prop)
    (point : ∀ a b, (∀ h, a h=b h ∨ ¬active (a h)) → F a ≤ F b)
    (μ ν : H → I → ℚ) (g : H → I → End)
    (hp : ∀ h i, 0 ≤ μ h i) (hq : ∀ h i, 0 ≤ ν h i)
    (balance : ∀ h, ∑ i,μ h i = ∑ i,ν h i)
    (cap : ∀ h i, active (g h i) → μ h i ≤ ν h i) :
    Masks.average μ g F ≤ Masks.average ν g F := by
  let π (h : H) (z : I × I) := move (μ h) (ν h) z.1 z.2
  have fst (h : H) (i : I) : (∑ j, if Prod.fst j=i then π h j else 0) = μ h i := by
    rw [Fintype.sum_prod_type,sum_comm]
    simpa [π] using moveRow (μ h) (ν h) (balance h) i
  have snd (h : H) (i : I) : (∑ j, if Prod.snd j=i then π h j else 0) = ν h i := by
    rw [Fintype.sum_prod_type]
    simpa [π] using moveCol (μ h) (ν h) (balance h) i
  rw [project μ g π Prod.fst fst,project ν g π Prod.snd snd]
  apply sum_le_sum
  intro y _
  by_cases z : ∏ h,π h (y h) = 0
  · simp [z]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun h _ =>
    movePos (μ h) (ν h) (hp h) (hq h) _ _))
  apply point
  intro h
  have nz : π h (y h) ≠ 0 := fun u => z (prod_eq_zero (mem_univ h) u)
  rcases moveNZ (μ h) (ν h) _ _ nz with eq|lt
  · exact Or.inl (congrArg (g h) eq)
  · exact Or.inr fun k => lt.not_ge (cap h _ k)

def repairBit (a : End) (y : Site) (b c : Bool) :=
  Pair a.x (step y b) ∨ Pair a.mid (step (step y b) c)

def repaired (y : Site) (a : H → End) := ∀ b c, ∃ h, repairBit (a h) y b c

omit [Fintype H] [DecidableEq H] in
theorem repaired_eq (p : Tapes H) (r : H → GuardWord) (y : Site) :
    repaired y (fun h => endAt (helper p h) (r h)) ↔ Joined p 2 44 y := by
  rw [lastMask]
  have e (h) : (endAt (helper p h) (r h)).mid = p.pos h 45 := (p.follows h 44).symm
  simp only [repaired,repairBit,e]
  rfl

theorem bitTouch {a : End} {y : Site} {b c : Bool} (h : repairBit a y b c) :
    Touches a.x y := by
  rcases h with (m|m)|(m|m)
  · exact ⟨false,c,b,c,congrArg (fun z => step z c) m.symm⟩
  · exact ⟨true,c,b,c,congrArg (fun z => step z c) m.symm⟩
  · exact ⟨a.u,false,b,c,m.symm⟩
  · exact ⟨a.u,true,b,c,m.symm⟩

def jointPay (x y : Site) (a : H → End) :=
  ∑ t : Column, PhysicalRanks.uniform t * Masks.ind (Guard a (realize x t) ∧ repaired y a)

omit [Fintype H] [DecidableEq H] in
theorem jointMono (x y : Site) (a b : H → End)
    (e : ∀ h, a h=b h ∨ ¬(Touches (a h).x x ∨ Touches (a h).x y)) :
    jointPay x y a ≤ jointPay x y b := by
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (by norm_num [PhysicalRanks.uniform])
  have mono : Guard a (realize x t) ∧ repaired y a → Guard b (realize x t) ∧ repaired y b := by
    rw [splitGuard,splitGuard]
    rintro ⟨m,n⟩
    constructor
    · intro i
      obtain ⟨h,u⟩ := m i
      exact ⟨h,by rw [←(e h).resolve_right (fun z => z (Or.inl (affectsTouch (suppliesAffects u))))]; exact u⟩
    intro i j
    obtain ⟨h,u⟩ := n i j
    exact ⟨h,by rw [←(e h).resolve_right (fun z => z (Or.inr (bitTouch u)))]; exact u⟩
  unfold Masks.ind
  split
  · rename_i m;rw [if_pos (mono m)]
  · split <;> norm_num

def jointMoment (x y : Site) (w : H → Site → ℚ) :=
  Masks.average (draws w) decode (jointPay x y)

theorem dominatesJoint (x y : Site) (w v : H → Site → ℚ)
    (hp : ∀ h s, 0 ≤ w h s) (hq : ∀ h s, 0 ≤ v h s)
    (balance : ∀ h, ∑ s,w h s = ∑ s,v h s)
    (cap : ∀ h s, Touches s x ∨ Touches s y → w h s ≤ v h s) :
    jointMoment x y w ≤ jointMoment x y v := by
  apply moveBound _ (fun a => Touches a.x x ∨ Touches a.x y) (jointMono x y)
  · intro h i;exact div_nonneg (hp h i.1) (Nat.cast_nonneg _)
  · intro h i;exact div_nonneg (hq h i.1) (Nat.cast_nonneg _)
  · intro h;unfold draws;rw [drawSum,drawSum,balance]
  · intro h i hit;exact div_le_div_of_nonneg_right (cap h i.1 hit) (Nat.cast_nonneg _)

#print axioms repaired_eq
#print axioms dominatesJoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
