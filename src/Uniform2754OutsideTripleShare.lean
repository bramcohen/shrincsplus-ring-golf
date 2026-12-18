import Uniform2754OutsideTripleCalendar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Witness
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {n : ℕ} (j : ℕ) (k : Fin 3) (a : Bucket n) (r : Ticket)
def multiplicity : ℚ := ∑ v : Names n, Masks.ind (pins j k a r v)
def splitPin (v : Names n) := Masks.ind (pins j k a r v) / multiplicity j k a r

theorem shares : Masks.ind (shape j 3 k n a r) = ∑ v, splitPin j k a r v := by
  unfold splitPin
  rw [←sum_div]
  change _ = multiplicity j k a r / multiplicity j k a r
  by_cases e : shape j 3 k n a r
  · obtain ⟨v,h⟩ := named e
    have nn (u : Names n) (_ : u ∈ univ) : 0 ≤ Masks.ind (pins j k a r u) := by
      unfold Masks.ind
      split <;> norm_num
    have pos : 0 < multiplicity j k a r := lt_of_lt_of_le (by simp [Masks.ind,h])
      (single_le_sum nn (mem_univ v))
    rw [div_self pos.ne']
    simp [Masks.ind,e]
  have z (v : Names n) : ¬pins j k a r v := fun h => e (pins_shape h)
  simp [multiplicity,Masks.ind,z,e]

def relabel (e : Equiv.Perm (Fin n)) : Equiv.Perm (Names n) where
  toFun v := (v.1,v.2.trans e.toEmbedding)
  invFun v := (v.1,v.2.trans e.symm.toEmbedding)
  left_inv v := by refine Prod.ext rfl ?_; ext; simp
  right_inv v := by refine Prod.ext rfl ?_; ext; simp

theorem sameMultiplicity (e : Equiv.Perm (Fin n)) :
    multiplicity j k (a ∘ e) r = multiplicity j k a r := by
  refine Fintype.sum_equiv (relabel e) _ _ fun v => ?_
  simp only [pins,fullPerm,FrameOf.marker,Event.tapes,Function.comp_apply]
  rfl

def splitPrice (v : Names n) := avg fun b : Bucket n =>
  Load.unitCap k * avg (fun x : Ticket => splitPin j k b x v)

theorem shareExchange (s : Fin 3) (f g : Fin 3 ↪ Fin n) :
    splitPrice j k (s,f) = splitPrice j k (s,g) := by
  obtain ⟨e,u⟩ := align g f univ
  have he (i) : e (g i) = f i := u i (mem_univ i)
  have v (b : Bucket n) (x : Ticket) :
      pins j k (b ∘ e) x (s,g) ↔ pins j k b x (s,f) := by
    simp only [pins,fullPerm,FrameOf.marker,Event.tapes,Function.comp_apply,he]
  unfold splitPrice avg
  apply congrArg (fun w : ℚ => w/Fintype.card (Bucket n))
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Ticket)) _ _ fun b => ?_
  change _ = Load.unitCap k * ((∑ x : Ticket, splitPin j k (b ∘ e) x (s,g)) / _)
  simp_rw [splitPin,sameMultiplicity,v]

theorem physicalExact (g : Fin 3 ↪ Fin n) :
    occurrenceCost (shape j 3) k n =
      (n.descFactorial 3:ℚ) * ∑ s : Fin 3,splitPrice j k (s,g) := by
  trans ∑ v : Names n,splitPrice j k v
  · unfold occurrenceCost splitPrice
    rw [←Partial.sumAvg8]
    apply congrArg avg
    funext b
    rw [←mul_sum,←Partial.sumAvg8]
    simp_rw [shares]
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro s _
  trans ∑ _ : Fin 3 ↪ Fin n,splitPrice j k (s,g)
  · exact sum_congr rfl (fun f _ => shareExchange j k s f g)
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]

#print axioms physicalExact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Witness
