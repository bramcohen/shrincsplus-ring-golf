import Alias29ContactsGrouped
namespace Short2755.Primary.RootGame.Alias29.Reentry.Frame
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 8000

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage}
  {b : ℕ} (f : Frame g) (u : ℕ) (o : Overlay b g)

def mainIso : f.Main ≃ ↥(centers g) where
  toFun j := ⟨j.val.val,mem_filter.mpr ⟨mem_univ _,j.property⟩⟩
  invFun j :=
    let c := (mem_filter.mp j.property).2
    ⟨⟨j.val,mem_filter.mpr ⟨mem_univ _,by rw [f.property j.val c];simp⟩⟩,c⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq H] in
theorem mainCard : Fintype.card f.Main = o.count.k := by
  rw [Fintype.card_congr f.mainIso,Fintype.card_coe]
  rfl

theorem totalCard : f.active.card = o.count.k + Fintype.card f.Early + Fintype.card f.Late := by
  rw [←Fintype.card_coe,Fintype.card_congr f.split]
  simp only [Groups,Fintype.card_sum,Fintype.card_fin,f.mainCard o,add_assoc]

variable {R : Type} [CommSemiring R] (ι : ℚ →+* R) (E L : R)

def token (g : Stage) (late : Bool) := if g.live then (1:R) else if late then L else E

omit [DecidableEq H] in
theorem powers :
    (∏ j : f.Act, token E L (g j.val) (f.late j.val)) =
      E^Fintype.card f.Early * L^Fintype.card f.Late := by
  let W : Groups (Fintype.card f.Main) (Fintype.card f.Early) (Fintype.card f.Late) → R :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => E) (fun _ => L))
  refine Eq.trans (Fintype.prod_equiv f.split _ W ?_) ?_
  · intro j
    obtain ⟨a,h⟩ := (Equiv.sumCompl (fun j : f.Act => (g j.val).live=true)).surjective j
    subst j
    rcases a with j|j
    · simp [token,W,split,j.property]
    obtain ⟨a,h⟩ := (Equiv.sumCompl (fun j : f.Side => f.late j.val.val=true)).surjective j
    subst j
    rcases a with j|j <;> simp [token,W,split,j.property,j.val.property]
  · rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp [W]

def alphabet (g : Stage) : Finset (Option Bool) :=
  if g.live then {some false} else {none,some false,some true}

theorem alphabetIff (q : H → Option Bool) :
    q ∈ Fintype.piFinset (fun j => alphabet (g j)) ↔
      ∀ j, (g j).live=true → q j=some false := by
  rw [Fintype.mem_piFinset]
  apply forall_congr'
  intro j
  cases e : (g j).live <;> simp [alphabet,e]
  cases q j with
  | none => simp
  | some a => cases a <;> simp

def weightAt (j : H) (a : Option Bool) : R :=
  if a=none then 1 else ι (Stage.price u b (o.bin j) (o.tagAt j) (a == some true)) *
    token E L (g j) (a == some true)

theorem weightEq :
    (∏ j, weightAt u o ι E L j (f.val j)) =
      ι (f.selection b u o) * (E^Fintype.card f.Early * L^Fintype.card f.Late) := by
  rw [←f.powers,selection,map_prod,←prod_mul_distrib]
  rw [←prod_subset (s₁:=f.active) (s₂:=univ) (subset_univ _) (by
    intro j _ hj
    have a : f.val j = none := by simpa [active] using hj
    simp [weightAt,a]),prod_subtype _ (fun j => Iff.rfl)]
  refine prod_congr ?_ ?_
  · congr 1
  intro j _
  rw [weightAt,if_neg (mem_filter.mp j.property).2]
  rfl

theorem generating :
    (∑ a : Frame g, ι (a.selection b u o) * (E^Fintype.card a.Early * L^Fintype.card a.Late)) =
    ∏ j, ∑ z ∈ alphabet (g j), weightAt u o ι E L j z := by
  rw [prod_univ_sum]
  rw [sum_subtype _ (fun q => alphabetIff q)]
  exact sum_congr rfl fun a _ => (a.weightEq u o ι E L).symm

#print axioms generating
#print axioms totalCard
end
end Short2755.Primary.RootGame.Alias29.Reentry.Frame
