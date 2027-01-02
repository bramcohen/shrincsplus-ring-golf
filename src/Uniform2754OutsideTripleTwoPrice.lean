import Uniform2754OutsideTripleMandatoryPair
import Uniform2754OutsideTripleRepairIID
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
section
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

theorem repaired (k : Fin 3) (t : ℕ) (ht : t≤19) {n : ℕ} (hn : n≤28) :
    occurrenceCost (failAt t) k n ≤ 678/1000000 * (Load.unitCap k * guardOnly n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pureGuard k n) (by norm_num : (0:ℚ) ≤ 678/1000000))
  have b (r : Ticket) : (avg fun a : Bucket n => Masks.ind (failAt t k n a r)) ≤
      678/1000000 * avg (fun a : Bucket n => Masks.ind (guardEvent k n a r)) := by
    have H := Repair.withTerminal k r ht hn (fun z => Masks.ind (serves k r z))
      (fun _ => ite_nonneg zero_le_one le_rfl)
    unfold Repair.mass at H
    simp_rw [serves_iff] at H
    unfold avg
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine le_trans ?_ H
    apply sum_le_sum
    intro a _
    by_cases e : Repair.repair t k n a r <;> simp [failAt,Masks.ind,e]
  have h := avgMono b
  rw [avgTimes (678/1000000:ℚ),Paired.swapAvg,Paired.swapAvg (fun r a => Masks.ind (guardEvent k n a r))] at h
  rw [occurrenceCost,occurrenceCost,avgTimes,avgTimes (Load.unitCap k)
    (fun a => avg (fun r => Masks.ind (guardEvent k n a r))),mul_left_comm (678/1000000:ℚ)]
  exact mul_le_mul_of_nonneg_left h (Load.capPos _)

def combined (n : ℕ) : ℚ := 678/1000000 + 678/1000000 +
  (n.descFactorial 1:ℚ)*(∏ _ : Fin 1, (4/2048^2*(2050/2048):ℚ)) +
  (n.descFactorial 2:ℚ)*(∏ _ : Fin 2, (2/2048*(2050/2048):ℚ))

theorem priced (k : Fin 3) {n : ℕ} (hn : n ≤ 28) :
    occurrenceCost regularHit k n ≤ combined n * (Load.unitCap k * guardOnly n) := by
  have rep := coverPrice (n:=n) k (fun r (_:Fin 1) (x:Ticket) => parent k r 7 x ∧ parent k r 19 x)
    (fun _ => 4/2048^2*(2050/2048)) repeated (by intro; norm_num) (fun r _ z => pairRate k r z)
    (by
      intro a r h
      obtain ⟨g,i,v⟩ := h
      exact ⟨g,⟨fun _=>i,fun _ _ _=>Subsingleton.elim _ _⟩, fun _=>v⟩)
  have sep := coverPrice (n:=n) k (demand k) (fun (_:Fin 2) => 2/2048*(2050/2048))
    separate (by intro; norm_num)
    (by
      intro r i z
      unfold demand
      split
      · exact parentRate k r 7 (Or.inl rfl) z
      exact parentRate k r 19 (Or.inr rfl) z)
    (fun _ _ h => h)
  exact (cut k n).trans ((add_le_add (add_le_add (add_le_add
    (repaired k 7 (by decide) hn) (repaired k 19 (by decide) hn)) rep) sep).trans_eq
    (by unfold combined; ring))

#print axioms priced
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.TwoCut
