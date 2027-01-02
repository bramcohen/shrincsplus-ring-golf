import Uniform2754OrdinaryHistoryProbePickMarketRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


variable {J N X : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    {p : X → Path} {v : J → ℚ} {r : Routing J} {d : Targets J}
    (j0 : J) (a : Aligned d v r) (tot : ∑ j,v j=1)
    (C : ∀ t,N → Center.Row p (target d t))
    (M : ℚ) (mass : ∀ t,(∏ i,(C t i).M)=M)
include a tot mass


include j0

theorem bareCenters (low : ∀ j,0 ≤ v j) (size : Fintype.card N ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw J), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool (C z.1), if Center.suffix (routed r z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target d z.1) x [] then (1:ℚ) else 0) ≤
      M * RimArithmetic.transfer (Fintype.card N) 0 := by
  by_cases h : M=0
  · have empty (t : SampleIndex) : Center.pool (C t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have pos : (0:ℚ) < ((Center.pool (C t)).filter fun y =>
          Center.words p y = Center.words p x).card :=
        Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
      have impossible := pos.trans_le (Center.fiber (C t) (Center.words p x))
      simp only [Center.total,prod_div_distrib,mass,h,zero_div,lt_self_iff_false] at impossible
    simp only [h,empty,sum_empty,mul_zero,sum_const_zero,zero_mul,le_refl]
  let u : SampleIndex := ⟨⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,
    ⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,(false,false,⟨0,⟨0,by decide⟩⟩),0,0⟩
  have pos : 0 < M := by
    apply lt_of_le_of_ne _ (Ne.symm h)
    rw [←mass u]
    exact prod_nonneg fun i _ => (Nat.cast_nonneg _).trans (sparseCount (C u i).cap)
  let m : SampleIndex → ℚ := fun _ => scale 0 / M
  have full (t : SampleIndex) : m t * Center.total (C t) = scale (Fintype.card N) := by
    rw [Center.total,prod_div_distrib,mass,prod_const,card_univ]
    unfold m scale
    field_simp
  have cheap := centersAlone j0 a tot m C full low
    (fun _ => div_nonneg (by unfold scale; positivity) pos.le) size
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cheap pos.le)
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro z _
  conv_rhs => rw [←mul_assoc,←mul_assoc,show M * m z.1=scale 0 from mul_div_cancel₀ _ h]


#print axioms bareCenters
end Seam.Pool

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


open Signed
def wholeList : {k : ℕ} → (Fin k → BidRow I p w q) → List (ℚ × ℚ)
  | 0,_ => []
  | _+1,a => whole a

theorem everyFlat (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Fin n → BidRow I p w q)
    (size : Fintype.card N + n ≤ 78) :
    direct v C a ≤ (∏ i,(C i).M) *
      Signed.mix (wholeList a) (rateTable (Fintype.card N)) 0 := by
  cases n with
  | succ n => exact flat v tot low left right C a size
  | zero =>
    rw [wholeList,Signed.mix,rateTable]
    split
    · simpa [pulse0] using raw v tot low C a
    unfold positiveParts
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _)
      ((Nat.cast_nonneg _).trans (centersPaid C)))
    have h := bareCenters q (futureAligned w q v tot left right) tot (futureCenters w q C)
      (∏ i,(C i).M) (fun _ => rfl) low (by simpa only [Nat.add_zero] using size)
    refine le_trans ?_ h
    unfold direct
    apply le_of_eq
    apply sum_congr rfl
    intro z _
    apply congrArg ((Pool.scale 0 * Rim.drawMass v z.2) * ·)
    apply sum_congr rfl
    intro x _
    rw [noAxes,sum_singleton]
    have hzero := exactSuffix (routed (futureRouting q) z.1) (fun u => (z.2 u).1)
      (fun u => (z.2 u).2) p (Pool.target (futureTargets w q) z.1) x
      (fun k : Fin 0 => read ((Fin.elim0 k : Atom I X)))
    simp at hzero
    have z0 : (∏ k,fee v (a k) (Fin.elim0 k))=1 := by simp
    rw [z0,one_mul]
    exact if_congr hzero.symm rfl rfl

#print axioms everyFlat
end Seam.PhysicalSum
end

section
namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Assignment Signed Reentry.Uniform2754.HighSource.Rolling
variable {D E F A W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype A] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq A] [DecidableEq W]
  [Fintype N] [DecidableEq N]

theorem pooledAny (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Owners D E F A W → Fin n → BidRow I p w q)
    (size : Fintype.card N + n ≤ 78)
    (base : ℚ) (g : D → Cost) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    (r : ℕ) {m : A → ℚ} {z : A → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : ℕ → Prices)
    (proof : ∀ x ∈ Assignment.rows (univ : Finset D) E F A W r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (wholeList (a x)) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = base*((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L)) :
    (∑ x ∈ Assignment.rows (univ : Finset D) E F A W r, direct v C (a x)) ≤
    (∏ i,(C i).M) * base * mix (L.map g)
      (Assignment.bill (Fintype.card D) (Fintype.card E) (Fintype.card F) (Fintype.card W)
        r cs (fun i k => mix (R k) (rateTable (Fintype.card N)) i)) 0 := by
  let f := rateTable (Fintype.card N)
  have zero : ∀ i,0 ≤ f i := rateLow _
  have cm : 0 ≤ ∏ i,(C i).M :=
    prod_nonneg fun i _ => (Nat.cast_nonneg _).trans (sparseCount (C i).cap)
  rw [←Assignment.contract (E:=E) (F:=F) (W:=W) g L h all r part,mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨K,ok,order,factor⟩ := proof x hx
  rw [mul_assoc (∏ i,(C i).M) base]
  refine (everyFlat v tot low left right C (a x) size).trans (mul_le_mul_of_nonneg_left ?_ cm)
  rw [Assignment.peel,←mul_assoc,←factor]
  exact PhysicalSum.cap ok order zero 0

#print axioms pooledAny
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Assignment Signed Reentry.Uniform2754.HighSource.Rolling
variable {D G A W : Type} [Fintype D] [Fintype G] [Fintype A] [Fintype W]
  [DecidableEq D] [DecidableEq G] [DecidableEq A] [DecidableEq W]
  [Fintype N] [DecidableEq N]

theorem fullAny (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Full D G A W → Fin n → BidRow I p w q)
    (size : Fintype.card N + n ≤ 78)
    (base : ℚ) (g : D → Cost) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    {m : A → ℚ} {z : A → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : Finset G → ℕ → ℕ → Prices)
    (proof : ∀ B : Finset G,∀ r ∈ range (Fintype.card D+1),
      ∀ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) A W r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (wholeList (a (Assignment.pack B x))) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R B r (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = base*((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L)) :
    (∑ x, direct v C (a x)) ≤
    ∑ B : Finset G,∑ r ∈ range (Fintype.card D+1),
    (∏ i,(C i).M) * base * mix (L.map g)
      (Assignment.bill (Fintype.card D) (Fintype.card G - B.card) B.card (Fintype.card W)
        r cs (fun i k => mix (R B r k) (rateTable (Fintype.card N)) i)) 0 := by
  rw [Assignment.decompose]
  apply sum_le_sum
  intro B _
  apply sum_le_sum
  intro r hr
  have h0 := PhysicalSum.pooledAny v tot low left right C (fun x => a (Assignment.pack B x))
    size base g L h all r part (R B r) (proof B r hr)
  simpa only [Fintype.card_coe,card_compl] using h0

#print axioms fullAny
end Seam.PhysicalSum
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {start : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w start b) (d : Fin 4) (q0 : Vector11)
  {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
  (early late : Chart)

open Signed Reentry.Uniform2754.HighSource.Rolling
def base := ∏ k,a.N (a.labels k)
theorem invoiceFactor : (∏ i,(a.centers i).M) * a.base = ∏ j,a.N j := by
  rw [←Equiv.prod_comp a.indexing a.N,Fintype.prod_sum_type]
  rfl

theorem rankTotal (q0 : Vector11) : ∑ j,uniformRank j=1 := by
  have nz : 0 < Fintype.card Vector11 := Fintype.card_pos_iff.mpr ⟨q0⟩
  simp only [uniformRank,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by positivity)]

theorem groupedCost (size : Fintype.card H ≤ 78)
    (order : Named D early.D late.D start b → Equiv.Perm (Fin (Fintype.card a.Away)))
    (g : (D ⊕ early.D) → Cost) (L : List (D ⊕ early.D)) (h : L.Nodup) (all : L.toFinset=univ)
    {m : (↥(Assignment.common start b)) → ℚ} {z : (↥(Assignment.common start b)) → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : Finset late.D → ℕ → ℕ → List (ℚ × ℚ))
    (proof : ∀ B : Finset late.D,∀ r ∈ range (Fintype.card (D ⊕ early.D)+1),
      ∀ x ∈ Assignment.rows (univ : Finset (D ⊕ early.D)) (↥(Bᶜ)) (↥B) (↥(Assignment.common start b)) (↥(Assignment.extra start b)) r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (wholeList (a.batchRow d q0 root score early late (Assignment.pack B x) (order (Assignment.pack B x)))) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R B r (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = a.base*((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L)) :
    (∑ x : Named D early.D late.D start b,packet start b early late (restored d a.Z a.indexing a.centers q0 root score) x) ≤
    ∑ B : Finset late.D,∑ r ∈ range (Fintype.card (D ⊕ early.D)+1),
    (∏ i,a.N i) * mix (L.map g)
      (Assignment.bill (Fintype.card (D ⊕ early.D)) (Fintype.card late.D - B.card) B.card (Fintype.card (↥(Assignment.extra start b)))
        r cs (fun i k => mix (R B r k) (rateTable (Fintype.card a.Live)) i)) 0 := by
  have cnt : Fintype.card a.Live + Fintype.card a.Away ≤ 78 := by
    rw [←Fintype.card_congr a.indexing,Fintype.card_sum,Fintype.card_fin] at size
    exact size
  let rows := fun y => a.batchRow d q0 root score early late y (order y)
  have hprice := fullAny uniformRank (rankTotal q0) (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    (fun _ _ => rfl) (fun _ _ => rfl) a.centers rows cnt a.base g L h all part R proof
  simp_rw [a.invoiceFactor] at hprice
  exact (sum_le_sum fun y _ => a.realized d q0 root score early late y (order y)).trans hprice

#print axioms groupedCost
end BatchData
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {start : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w start b) (d : Fin 4) (q0 : Vector11)
  {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
  (early late : Chart)

open Signed Reentry.Uniform2754.HighSource.Rolling

inductive Accepted (value : ℚ) : Prop
  | group
    (order : Named D early.D late.D start b → Equiv.Perm (Fin (Fintype.card a.Away)))
    (g : (D ⊕ early.D) → Cost) (L : List (D ⊕ early.D)) (h : L.Nodup) (all : L.toFinset=univ)
    {m : (↥(Assignment.common start b)) → ℚ} {z : (↥(Assignment.common start b)) → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : Finset late.D → ℕ → ℕ → List (ℚ × ℚ))
    (proof : ∀ B : Finset late.D,∀ r ∈ range (Fintype.card (D ⊕ early.D)+1),
      ∀ x ∈ Assignment.rows (univ : Finset (D ⊕ early.D)) (↥(Bᶜ)) (↥B) (↥(Assignment.common start b)) (↥(Assignment.extra start b)) r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (wholeList (a.batchRow d q0 root score early late (Assignment.pack B x) (order (Assignment.pack B x)))) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R B r (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = a.base*((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L))
    (valueOK : (∑ B : Finset late.D,∑ r ∈ range (Fintype.card (D ⊕ early.D)+1),
    (∏ i,a.N i) * mix (L.map g)
      (Assignment.bill (Fintype.card (D ⊕ early.D)) (Fintype.card late.D - B.card) B.card (Fintype.card (↥(Assignment.extra start b)))
        r cs (fun i k => mix (R B r k) (rateTable (Fintype.card a.Live)) i)) 0) ≤ value)

  | itemized
    (order : Named D early.D late.D start b → Equiv.Perm (Fin (Fintype.card a.Away)))
    (valueOK : (∑ y : Named D early.D late.D start b,
        (∏ i,(a.centers i).M) *
        mix (wholeList (a.batchRow d q0 root score early late y (order y)))
          (rateTable (Fintype.card a.Live)) 0) ≤ value)

theorem earned (size : Fintype.card H ≤ 78) {value : ℚ}
    (cert : a.Accepted d q0 root score early late value) :
    (∑ x : Named D early.D late.D start b,packet start b early late
      (restored d a.Z a.indexing a.centers q0 root score) x) ≤ value := by
  cases cert with
  | group order g L nodup cover part R proof valueOK =>
    exact (a.groupedCost d q0 root score early late size order g L nodup cover part R proof).trans valueOK

  | itemized order valueOK =>
    refine le_trans ?_ valueOK
    apply sum_le_sum
    intro y _
    have cnt : Fintype.card a.Live + Fintype.card a.Away ≤ 78 := by
      rw [←Fintype.card_congr a.indexing,Fintype.card_sum,Fintype.card_fin] at size
      exact size
    exact (a.realized d q0 root score early late y (order y)).trans
      (everyFlat uniformRank (rankTotal q0) (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
        (fun _ _ => rfl) (fun _ _ => rfl) a.centers _ cnt)

#print axioms earned
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
