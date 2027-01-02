import Uniform2754ChainOrderedProofFresh
import Uniform2754ChainOrderedProofCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


theorem mixedSlot (c : Clock xs) (B : Bool) (S F : Finset (Fin n)) (D T : Fin n → ℕ)
    (Y : Fin n → Site) (R : Fin n → ℚ) (hh : h ≤ 11) (last : j+h ≤ 45)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs)
    (ok : ∀ a ∈ S, a ∈ owners xs ∧ c.start a ≤ D a ∧ j+1+D a ≤ T a ∧ T a ≤ 46)
    (extra : ∀ a ∈ F, a ∉ owners xs ∧ begins v a ≤ T a ∧ T a ≤ 46 ∧ bill v a (T a) ≤ R a) :
    probability (slot v c B (S ∪ F) T Y) ≤
      probability (Reentry.Uniform2754.HighSource.history v.H) * Reentry.Uniform2754.HighSource.sizeFactor xs.length *
      (∏ a ∈ owners xs, v.unit a) * (1/2) * ((∏ a ∈ S, recent c D a) * ∏ a ∈ F, R a) := by
  let P := fun a y => (Event.path k y).site (T a)=Y a
  let rate := fun a => if a ∈ S then recent c D a else R a
  have sep : Disjoint S F := disjoint_left.mpr fun a u v' => (extra a v').1 (ok a u).1
  have eq : ((∏ a ∈ S, recent c D a) * ∏ a ∈ F, R a) = ∏ a ∈ S ∪ F, rate a := by
    rw [prod_union sep]
    exact congrArg₂ (· * ·) (prod_congr rfl (fun a ha => (if_pos ha).symm))
      (prod_congr rfl (fun a ha => (if_neg (disjoint_right.mp sep ha)).symm))
  rw [eq]
  have nn (a : Fin n) (m : a ∈ S ∪ F) : 0 ≤ rate a := by
    unfold rate
    split
    · unfold recent; positivity
    · exact le_trans (by unfold bill; positivity) (extra a ((mem_union.mp m).resolve_left ‹_›)).2.2.2
  have each (a : Fin n) (m : a ∈ S ∪ F) :
      probability (fun y => issued v c B a y ∧ P a y) ≤
      probability (issued v c B a) * rate a := by
    unfold rate
    split
    · obtain ⟨_,l,u,t⟩ := ok a ‹_›
      apply le_trans (pointAfter (issuedFree v c B e last a) (by omega) t (Y a))
      apply mul_le_mul_of_nonneg_left _ (probNN _)
      unfold recent
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · obtain ⟨old,lo,hi,p⟩ := extra a ((mem_union.mp m).resolve_left ‹_›)
      exact (freshPoint v c B a old (T a) (Y a) hi lo).trans
        (mul_le_mul_of_nonneg_left p (probNN _))
  refine le_trans ?_ ((historyHit _ _ (Subset.refl _) _ P _ each).trans
    (mul_le_mul_of_nonneg_right ((issuedHalf v c B e last).trans
      (mul_le_mul_of_nonneg_right (markedBound v hh (by omega) hb e) (by norm_num)))
      (prod_nonneg nn)))
  apply probMono
  intro X u
  refine ⟨u.1,?_⟩
  intro i hi
  have add (Q : Fin n → Ticket → Prop) (w : Q i (X i)) : i ∈ liveSet (S ∪ F) Q X :=
    mem_filter.mpr ⟨hi,w⟩
  exact add P (u.2 i hi)
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

abbrev Booking (A : Finset (Fin n)) (m : ℕ) := Bool × (↥A ↪ Fin m)

theorem book (c : Clock xs) (S F : Finset (Fin n)) (D : Fin n → ℕ)
    (R : Fin n → ℚ) (nn : ∀ a ∈ F, 0 ≤ R a) (hh : h ≤ 11) (last : j+h ≤ 45)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs)
    (m : ℕ) (T : Booking (S ∪ F) m → Fin n → ℕ) (Y : Booking (S ∪ F) m → Fin n → Site)
    (A : Bucket n → Prop)
    (cover : ∀ X, A X → ∃ w : Booking (S ∪ F) m,
      slot v c w.1 (S ∪ F) (T w) (Y w) X ∧
      (∀ a ∈ S, a ∈ owners xs ∧ c.start a ≤ D a ∧ j+1+D a ≤ T w a ∧ T w a ≤ 46) ∧
      (∀ a ∈ F, a ∉ owners xs ∧ begins v a ≤ T w a ∧ T w a ≤ 46 ∧ bill v a (T w a) ≤ R a)) :
    probability A ≤
      probability (Reentry.Uniform2754.HighSource.history v.H) * Reentry.Uniform2754.HighSource.sizeFactor xs.length *
      (∏ a ∈ owners xs, v.unit a) * m.descFactorial (S ∪ F).card *
      ((∏ a ∈ S, recent c D a) * ∏ a ∈ F, R a) := by
  let tested := fun w : Booking (S ∪ F) m => fun X =>
      slot v c w.1 (S ∪ F) (T w) (Y w) X ∧
      (∀ a ∈ S, a ∈ owners xs ∧ c.start a ≤ D a ∧ j+1+D a ≤ T w a ∧ T w a ≤ 46) ∧
      (∀ a ∈ F, a ∉ owners xs ∧ begins v a ≤ T w a ∧ T w a ≤ 46 ∧ bill v a (T w a) ≤ R a)
  let p := probability (Reentry.Uniform2754.HighSource.history v.H) *
      Reentry.Uniform2754.HighSource.sizeFactor xs.length * ∏ a ∈ owners xs, v.unit a
  let q := ((∏ a ∈ S, recent c D a) * ∏ a ∈ F, R a)
  refine (bucketUnion A univ tested (fun _ => p*(1/2)*q) ?_ ?_).trans ?_
  · intro X a
    obtain ⟨w,hw⟩ := cover X a
    exact ⟨w,mem_univ _,hw⟩
  · intro w _
    by_cases ex : ∃ X, tested w X
    · obtain ⟨_,_,s,f⟩ := ex
      exact (probMono (fun X (a : tested w X) => a.1)).trans
        (mixedSlot v c w.1 S F D (T w) (Y w) R hh last hb e s f)
    have z : tested w = fun _ => False := by
      funext X
      exact propext ⟨fun g => ex ⟨X,g⟩,False.elim⟩
    have hp : 0 ≤ p := (probNN _).trans (markedBound v hh (by omega) hb e)
    have hq : 0 ≤ q := mul_nonneg (prod_nonneg (fun a _ => by unfold recent; positivity)) (prod_nonneg nn)
    rw [z,show probability (fun _ : Bucket n => False)=0 by simp [probability,avg,Masks.ind]]
    positivity
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul]
  push_cast
  unfold p q
  exact le_of_eq (by ring)
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


def Appointments (c : Clock xs) (S F : Finset (Fin n)) (D : Fin n → ℕ)
    (R : Fin n → ℚ) (m : ℕ) (A : Bucket n → Prop) :=
    ∃ (T : Booking (S ∪ F) m → Fin n → ℕ) (Y : Booking (S ∪ F) m → Fin n → Site),
    ∀ X, A X → ∃ w : Booking (S ∪ F) m,
      slot v c w.1 (S ∪ F) (T w) (Y w) X ∧
      (∀ a ∈ S, a ∈ owners xs ∧ c.start a ≤ D a ∧ j+1+D a ≤ T w a ∧ T w a ≤ 46) ∧
      (∀ a ∈ F, a ∉ owners xs ∧ begins v a ≤ T w a ∧ T w a ≤ 46 ∧ bill v a (T w a) ≤ R a)

theorem orderFresh (c : Clock xs) (S pool : Finset (Fin n)) (D : Fin n → ℕ)
    (R : Fin n → ℚ) (nn : ∀ a ∈ pool, 0 ≤ R a) (sep : Disjoint S pool)
    (hh : h ≤ 11) (last : j+h ≤ 45)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs)
    (f : ℕ) (A : Bucket n → Prop) (B : Finset (Fin n) → Bucket n → Prop)
    (cover : ∀ X, A X → ∃ F ∈ pool.powersetCard f, B F X)
    (each : ∀ F ∈ pool.powersetCard f, Appointments v c S F D R (S.card+f) (B F)) :
    probability A ≤
      probability (Reentry.Uniform2754.HighSource.history v.H) * Reentry.Uniform2754.HighSource.sizeFactor xs.length *
      (∏ a ∈ owners xs, v.unit a) * (S.card+f).descFactorial S.card *
      (∏ a ∈ S, recent c D a) * orderedCost pool R f := by
  rw [orderedCost,subsetCost,mul_sum,mul_sum]
  refine bucketUnion A _ B _ cover ?_
  intro F hf
  obtain ⟨T,Y,good⟩ := each F hf
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hf
  refine (book v c S F D R (fun a ha => nn a (sub ha)) hh last hb e (S.card+f) T Y (B F) good).trans_eq ?_
  have eq := Nat.factorial_mul_descFactorial (show S.card ≤ S.card+f by omega)
  rw [show S.card+f-S.card=f by omega] at eq
  rw [card_union_of_disjoint (sep.mono_right sub),card,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_self,mul_one,←eq,Nat.cast_mul]
  ring
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


theorem activeUnion {Ω : Type} [Fintype Ω] (A B : Finset (Fin n)) (sep : Disjoint A B)
    (r : Fin n → ℚ) (m f : ℕ) (p : ℚ) (E : Ω → Prop)
    (φ : Finset (Fin n) → Equiv.Perm (Fin m) → Ω → Prop)
    (cover : ∀ X, E X → ∃ L ∈ A.powersetCard m, ∃ σ, φ L σ X)
    (each : ∀ L ∈ A.powersetCard m, ∀ σ, probability (φ L σ) ≤
      p * (∏ a ∈ L, r a) * orderedCost ((A \ L) ∪ B) r f) :
    probability E ≤ p * activeCost A B r m f := by
  rw [←pricedOrder A B sep,mul_sum,mul_sum]
  refine bucketUnion E _ (fun L X => ∃ σ, φ L σ X) _ cover ?_
  intro L hL
  have bound := bucketUnion (fun X => ∃ σ, φ L σ X) univ (φ L)
    (fun _ => p * (∏ a ∈ L, r a) * orderedCost ((A \ L) ∪ B) r f)
    (fun _ h => by obtain ⟨σ,t⟩ := h;exact ⟨σ,mem_univ _,t⟩) (fun σ _ => each L hL σ)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at bound
  exact bound.trans_eq (by ring)

theorem singleMenu (A B : Finset (Fin n)) (sep : Disjoint A B)
    (r : Fin n → ℚ) (nn : ∀ a, 0 ≤ r a) (d : ℚ) (dn : 0 ≤ d)
    (fee : ∀ a ∈ A, v.unit a ≤ r a * d) (ha : owners xs ⊆ A)
    (c : Clock xs) (S : Finset (Fin n)) (sub : S ⊆ owners xs) (D : Fin n → ℕ)
    (hh : h ≤ 11) (last : j+h ≤ 45) (short : xs.length ≤ 10)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs)
    (f : ℕ) (E : Bucket n → Prop) (φ : Finset (Fin n) → Bucket n → Prop)
    (cover : ∀ X, E X → ∃ F ∈ ((A \ owners xs) ∪ B).powersetCard f, φ F X)
    (each : ∀ F ∈ ((A \ owners xs) ∪ B).powersetCard f,
      Appointments v c S F D r (S.card+f) (φ F)) :
    probability E ≤
      (probability (Reentry.Uniform2754.HighSource.history v.H) * d^xs.length *
       (S.card+f).descFactorial S.card * (∏ a ∈ S, recent c D a)) *
      (∏ a ∈ owners xs,r a) * orderedCost ((A \ owners xs) ∪ B) r f := by
  have dis : Disjoint S ((A \ owners xs) ∪ B) := by
    refine disjoint_left.mpr fun a u w => ?_
    rcases mem_union.mp w with y|y
    · exact (mem_sdiff.mp y).2 (sub u)
    · exact disjoint_left.mp sep (ha (sub u)) y
  have usd := orderFresh v c S _ D r (fun a _ => nn a) dis hh last hb e f E φ cover each
  have count := (mem_powersetCard.mp (menuCode e hh (.inr (by omega))).2.1).2
  have sf : Reentry.Uniform2754.HighSource.sizeFactor xs.length=1 := by
    unfold Reentry.Uniform2754.HighSource.sizeFactor
    rw [if_neg (by omega)]
  rw [sf,mul_one] at usd
  have changeP := prod_le_prod (s:=owners xs) (f:=v.unit) (g:=fun a => r a * d)
    (fun a _ => by
      unfold Population.unit Population.base datedRate
      have g : 1 ≤ degreeScale k.val (j+1) := le_max_left ..
      have : 0 ≤ degreeScale k.val (j+1) := by linarith
      split_ifs <;> positivity)
    (fun a z => fee a (ha z))
  rw [prod_mul_distrib,prod_const,count] at changeP
  have pr := probNN (Reentry.Uniform2754.HighSource.history v.H)
  have fresh : 0 ≤ orderedCost ((A \ owners xs) ∪ B) r f := by
    unfold orderedCost subsetCost
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg fun a _ => nn a)
  have old : 0 ≤ ∏ a ∈ S, recent c D a := prod_nonneg fun _ _ => by unfold recent;positivity
  refine usd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left changeP pr) (by positivity))
    old) fresh).trans_eq ?_)
  ring
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

variable {g : List Tile} {p : Fin 44}
structure Lineup (p : Fin 44) (g : List Tile) (xs : List (Cover.Mark (Fin n))) where
  c : Clock xs
  key : Fin g.length ↪ Fin n
  track : ∀ i : Fin g.length, ∃ l : Fin xs.length, l.val=i.val ∧ (xs.get l).key=key i
  mem : ∀ i, key i ∈ owners xs
  D : Fin n → ℕ
  starts : ∀ i, c.start (key i) = used g i
  days : ∀ i, D (key i) = farAge p i.val
  near : ∀ i : Fin g.length, i.val+1=g.length → key i=c.near.key

theorem lineup (p : Fin 44) (e : realization k x j h b xs) (hh : h ≤ 11) (hl : xs.length ≤ 11)
    (he : xs.map Cover.forget=g) (pos : 0 < g.length) : Nonempty (Lineup p g xs) := by
  have l : g.length=xs.length := by rw [←he,List.length_map]
  let entry := fun i : Fin g.length => xs.get (Fin.cast l i)
  let key : Fin g.length ↪ Fin n :=
    ⟨fun i => (entry i).key, (Cover.distinct e hh hl).comp (Fin.cast_injective l)⟩
  let r : Fin g.length := ⟨g.length-1,by omega⟩
  have hm (i : Fin g.length) : entry i ∈ xs := List.get_mem _ _
  obtain ⟨c,near,depth⟩ := buildClock e hh hl (entry r) (hm r)
  have label : key r=c.near.key := by rw [near];rfl
  have iff (i : Fin g.length) : key i=c.near.key ↔ i.val+1=g.length := by
    rw [←label,key.injective.eq_iff,Fin.ext_iff]
    unfold r; simp only;omega
  let D := Function.extend key (fun i => farAge p i.val) (fun _ => 0)
  refine ⟨⟨c,key,fun i => ⟨Fin.cast l i,rfl,rfl⟩,fun i => owns (hm i),D,?_,?_,fun i => (iff i).mpr⟩⟩
  · intro i
    unfold Clock.start used
    rw [if_congr (iff i) rfl rfl,show c.depth (key i)=(entry i).i from depth _ (hm i)]
    have eq : Cover.forget (entry i) = g.get i := by
      subst g
      simp only [entry,List.get_eq_getElem,List.getElem_map,Fin.val_cast]
    rw [←eq]
    rfl
  exact fun i => key.injective.extend_apply _ _ i

theorem Lineup.product (w : Lineup p g xs) (S : Finset (Fin g.length)) :
    (∏ a ∈ S.map w.key, recent w.c w.D a) = ∏ i ∈ S, fee p g i := by
  rw [prod_map]
  apply prod_congr rfl
  intro i _
  unfold recent fee
  rw [w.starts,w.days,min_eq_right (by unfold farAge;split_ifs <;> omega)]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
