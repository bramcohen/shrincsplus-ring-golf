import Uniform2754OutsideTripleTensorCover
import Uniform2754OutsideTripleResidualGuard
import Uniform2754OutsideTripleRepairProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.TwoCut
open Contacts Batch Finset Tensor
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

def failAt (t : ℕ) : Occurrence := fun k n a r =>
  Repair.repair t k n a r ∧ guardEvent k n a r

def parentAt (k : Fin 3) (r : Ticket) (t : ℕ) (x : Ticket) :=
  Pair ((Event.path k x).site t) (Sibling (Event.path k r) t)

def repeated : Occurrence := fun k n a r =>
  guardEvent k n a r ∧ ∃ i, parentAt k r 7 (a i) ∧ parentAt k r 19 (a i)

def demand (k : Fin 3) (r : Ticket) (i : Fin 2) := parentAt k r (if i=0 then 7 else 19)

def separate : Occurrence := fun k n a r =>
  guardEvent k n a r ∧ ∃ v : Fin 2 ↪ Fin n,∀ i,demand k r i (a (v i))

variable {k : Fin 3} {n : ℕ} {a : Bucket n} {r : Ticket}
theorem contact (t : ℕ) (ht : t < 44) (reg : regularHit k n a r) (ok : ¬failAt t k n a r) :
    ∃ i,parentAt k r t (a i) := by
  have h : Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t := by
    by_contra g
    exact ok ⟨⟨reg.1 t ht,g⟩,reg.2⟩
  have stepHit (i : Fin n) (b : Bool) (e : step ((Event.path k (a i)).site t) b =
      Sibling (Event.path k r) t) : parentAt k r t (a i) := by
    cases b
    · exact Or.inl e.symm
    exact Or.inr e.symm
  rcases h with ⟨i,h⟩|⟨i,h,_⟩
  · change (Event.path k (a i)).site (t+1) = _ at h
    rw [(Event.path k (a i)).follows] at h
    exact ⟨i,stepHit i _ h⟩
  exact ⟨i,stepHit i (!(Event.tapes k a).dir i t) h⟩

theorem casesOf (h : regularHit k n a r) :
    failAt 7 k n a r ∨ failAt 19 k n a r ∨ repeated k n a r ∨ separate k n a r := by
  by_cases u : failAt 7 k n a r
  · exact Or.inl u
  by_cases v : failAt 19 k n a r
  · exact Or.inr (Or.inl v)
  obtain ⟨i,e⟩ := contact 7 (by decide) h u
  obtain ⟨l,f⟩ := contact 19 (by decide) h v
  refine Or.inr (Or.inr ?_)
  by_cases eq : i=l
  · subst l; exact Or.inl ⟨h.2,i,e,f⟩
  have inj : Function.Injective (![i,l] : Fin 2 → Fin n) := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [eq,Ne.symm eq]
  refine Or.inr ⟨h.2,⟨![i,l],inj⟩,?_⟩
  intro x
  fin_cases x
  · exact e
  exact f

private theorem or4 (p a b c d : Prop) (h : p → a ∨ b ∨ c ∨ d) :
    Masks.ind p ≤ Masks.ind a + Masks.ind b + Masks.ind c + Masks.ind d := by
  unfold Masks.ind
  split_ifs <;> first | norm_num1 | tauto
  all_goals tauto

theorem cut (k : Fin 3) (n : ℕ) :
    occurrenceCost regularHit k n ≤ occurrenceCost (failAt 7) k n +
    occurrenceCost (failAt 19) k n + occurrenceCost repeated k n + occurrenceCost separate k n := by
  unfold occurrenceCost
  simp only [←avgPlus,←mul_add]
  apply avgMono
  intro a
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro r
  exact or4 _ _ _ _ _ casesOf

#print axioms cut
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.TwoCut
