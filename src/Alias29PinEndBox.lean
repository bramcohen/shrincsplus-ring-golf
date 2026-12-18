import Alias29PinEndPay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {X : Type} {p : X → Path} {S : Finset X} {M : ℚ} {w : Path}
    {u : ℕ} {key : X → Fin u} {g : Status}
def pool (p : X → Path) (w : Path) (S : Finset X) (r : Run) :=
  S.filter fun x => Models8 (p x) w r
def bandBox (p : X → Path) (w : Path) (S : Finset X) (r : Run) : Option Pin → Finset (X × Column)
  | none => pool p w S r ×ˢ univ
  | some e => (S ×ˢ univ).filter fun x => extendedSite (p x.1) x.2 e.1 = e.2
def bandCost (u : ℕ) (g : Status) (r : Run) : Option Pin → ℚ
  | none => ordinaryFee u g r
  | some e => startPin u 9 (min e.1 44) g
def bandValid (g : Status) (r : Run) (o : Option Pin) :=
  r.valid8 ∧ (r.atSlot 0).central=g.live ∧ ∀ e, o=some e → r=.dark ∧ 36≤e.1
theorem priceBand (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w S 9 M g) {r : Run} {o : Option Pin} (v : bandValid g r o) :
    ((bandBox p w S r o).card:ℚ) ≤ (M*bandCost u g r o)*1020 := by
  cases o with
  | none =>
    rw [bandBox,card_product,card_univ,cardColumn,Nat.cast_mul,bandCost]
    have z : ((pool p w S r).card:ℚ) ≤ M*ordinaryFee u g r :=
      ordinaryCount hu hw old (filter_subset _ _) v.1 v.2.1 (fun _ hx => (mem_filter.mp hx).2)
    rw [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right z (by positivity)
  | some e =>
    rw [bandBox,bandCost,←sum_boole, sum_product,sum_comm]
    have h (c : Column) :
        (((S.filter fun x => extendedSite (p x) c e.1=e.2).card):ℚ) ≤ M * startPin u 9 (min e.1 44) g :=
      endMark hw old (filter_subset _ _) (v.2.2 e rfl).2 (c:=c) (fun _ hx _ hy =>
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    simp only [sum_boole]
    refine (sum_le_sum (fun c _ => h c)).trans ?_
    rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
#print axioms priceBand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
