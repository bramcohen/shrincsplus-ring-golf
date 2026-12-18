import Uniform2754ChainRepairGapSmallCover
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


namespace SheetMass
variable {S : Finset Spot}

def shifted (K d N b : ℕ) : ℚ := if K ≤ d+b then freshCount N b else 0
theorem shiftedNN (K d N b : ℕ) : 0 ≤ shifted K d N b := by
  unfold shifted freshCount;split <;> positivity
theorem raised (K D : ℕ) (R : Fin n → Spot → ℚ) (pos : ∀ i z,0≤R i z)
    (ys : List (Fin n)) (nd : ys.Nodup) (T : Finset (Fin n)) (F : Finset (Fin n)) (rem : T\ys.toFinset=F)
    (l : Demand n) (y : ℤ) (seen : ∀ i∈ys,∃ t∈l,t.key=i ∧ R i=slotRate y (bare t))
    (budget : K+ys.length ≤ D+S.card) (freshR : ∀ i∈F,∀ z,R i z=1/2048) :
    all R T S ≤ expand (shifted K D F.card) (fun t => slotRate y (bare t)) l S := by
  induction ys generalizing T S l with
  | nil =>
    simp only [List.toFinset_nil,sdiff_empty] at rem
    subst T
    refine (fresh R S (T:=F) (fun i m z _ => freshR i m z)).trans ?_
    have l := extra (shiftedNN K D F.card) (fun (x : Mark (Fin n)) z => show 0 ≤ slotRate y (bare x) z from followNN ..) l S
    rw [shifted,if_pos (by simpa using budget)] at l
    exact l
  | cons i ys ih =>
    have e : T.erase i\ys.toFinset=F := by
      rw [←rem]
      ext x
      simp only [mem_sdiff,mem_erase,List.mem_toFinset,List.mem_cons]
      tauto
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨u,m,g,r⟩ := seen _ (List.mem_cons_self ..)
    have pre : ∀ a∈ys,∃ t∈l.erase u,t.key=a ∧ R a=slotRate y (bare t) := by
      intro a ma
      obtain ⟨t,mt,f,q⟩ := seen a (List.mem_cons_of_mem _ ma)
      refine ⟨t,(List.mem_erase_of_ne ?_).mpr mt,f,q⟩
      intro e
      subst t
      exact ne (g ▸ f ▸ ma)
    have eq := liftHead (W:=fun t => slotRate y (bare t)) (f:=shifted K D F.card) u l m S
    rw [eq,expand]
    refine (consume pos i T S).trans (add_le_add (ih nd _ e _ pre (by simp only [List.length_cons] at budget;omega)) (sum_le_sum fun z _ => ?_))
    rw [←r]
    apply mul_le_mul_of_nonneg_left _ (pos _ _)
    refine ih nd _ e _ pre ?_
    simp only [List.length_cons] at budget
    rw [card_erase_of_mem ‹z∈S›]
    have := card_pos.mpr ⟨z,‹z∈S›⟩
    omega
#print axioms raised
end SheetMass
namespace Plan
open SheetMass
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)
theorem raisedMass (sub : s⊆slotsHere d.w.width d.w.depth) :
    d.mass s ≤ d.prior * SheetMass.expand (SheetMass.shifted s.card (code xs).degree (unused xs).card) (SheetMass.slotRate (y+d.w.offset))
      (xs.map SheetMass.bare) s := by
  have fresh (i : Fin n) (m : i∈unused xs) (z : Spot) : d.rateR i z=1/2048 :=
    if_neg fun t => (mem_sdiff.mp m).2 (List.mem_toFinset.mpr t)
  have pos (i z) : 0≤d.rateR i z := by
    unfold rateR
    split
    · exact followNN _ _ _ _
    norm_num
  have cardEq : (names xs).length=(code xs).degree := by
    have nd : (names xs).Nodup := by simp [names,List.nodup_dedup]
    have e : (names xs).toFinset=owners xs := by ext i;exact List.mem_toFinset.trans (nameMembership xs i)
    rw [←List.toFinset_card_of_nodup nd,e]
    rfl
  have q := SheetMass.raised (S:=s) s.card (code xs).degree d.rateR pos (names xs) (by simp [names,List.nodup_dedup])
    univ (unused xs) rfl xs (y+d.w.offset) (fun a h =>
      ⟨latest xs a,(latestSpec xs h).1,(latestSpec xs h).2.1,funext fun _ => if_pos h⟩) (by omega) fresh
  rw [SheetMass.map_eq] at q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q d.priorNN)
  simp only [SheetMass.all,SheetMass.routes,mem_univ,implies_true,filter_true,mul_sum,mass]
  refine sum_le_sum fun a _ => ?_
  rw [prior,mul_assoc,baseMass]
  exact mul_le_mul_of_nonneg_left (SheetMass.charges _ _ _ _ _ _ a
    (fun i z h => d.feeR z (sub h) i)) (probNN _)
#print axioms raisedMass
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

