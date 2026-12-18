import Alias29PinAllGroup
import Alias29PinAllAverage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8100
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status} {R : Ranks H}
def runList8 : Finset Run :=
  insert .dark ((range 9).image Run.initial ∪ (range 8).image Run.visit ∪
      (range 8).image Run.send ∪ ((range 8) ×ˢ (range 9)).image (fun x => Run.joins x.1 x.2))
theorem listed8 {r : Run} (v : r.valid8) : r ∈ runList8 := by
  cases r <;> simp [Run.valid8,runList8] at * <;> omega
def allowed8 (g : H → Status) (k : Bundle8 H) :=
  let U := k.1
  let r := k.2.1
  let s := k.2.2
  s.card ≤ 4 ∧ ∀ j, (r j).valid8 ∧ ((r j).atSlot 0).central=(g j).live ∧
    (j ∈ U → (g j).live=false) ∧ ((r j).toll=1 → j ∈ U) ∧
    (j ∈ s → ((r j).atSlot 7).live=true ∨ (r j=.dark ∧ j ∈ U))
def ledger8 (g : H → Status) :=
  (univ ×ˢ (Fintype.piFinset (fun _ : H => runList8) ×ˢ univ)).filter (allowed8 g)
theorem farStart {r : Run} (t : r.toll=1) : (r.atSlot 0).central=false := by
  cases r <;> simp [Run.toll,Run.atSlot,Event.central] at * <;> split_ifs <;> first | rfl | omega
theorem tagMem {t : Whole H} (ok : t.possible w R g) : tag8 t ∈ ledger8 g := by
  have f := ok.1
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨Fintype.mem_piFinset.mpr fun j => listed8 (f.1 j).1,mem_univ _⟩⟩,ok.2.1,?_⟩
  intro j
  have v := f.1 j
  refine ⟨v.1,v.2.1,?_,fun h => mem_filter.mpr ⟨mem_univ _,.inl h⟩,?_⟩
  · intro h
    have a : t.active j := (mem_filter.mp h).2
    rw [←v.2.1]
    rcases a with z|z|z
    · exact farStart z
    · have d := (mem_filter.mp ((markedIff f j).mpr z)).2.1
      rw [d];rfl
    rw [z.2];rfl
  intro h
  exact ((f.2 j h).2).imp_right fun d => ⟨d,mem_filter.mpr ⟨mem_univ _,.inr (.inr ⟨h,d⟩)⟩⟩
#print axioms tagMem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
