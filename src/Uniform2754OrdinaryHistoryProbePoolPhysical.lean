import Uniform2754OrdinaryHistoryProbePoolIndex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


section
variable {J N X : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    {p : X → Path} {v : J → ℚ} {r : Routing J} {d : Targets J}
    (j0 : J) (a : Aligned d v r) (tot : ∑ j,v j=1)
    (m : SampleIndex → ℚ) (C : ∀ t,N → Center.Row p (target d t))
    (mass : ∀ t,m t * Center.total (C t)=scale (Fintype.card N))
include a tot mass


theorem sampleRate (k : ℕ) (size : Fintype.card N + k ≤ 78) :
    atRate radius (fun i => ∑ z : SampleIndex × (N → Rim.Draw J), ∑ b,
        (m z.1 * Rim.drawMass v z.2) * Center.total (C z.1) *
        moment j0 v (recorded (target d z.1) (routed r z.1) (twoMenu (target d z.1)))
          (Center.rest (routed r z.1) (twoMenu (target d z.1))
            (fun u => (z.2 u).1) (fun u => (z.2 u).2)
            (target d z.1) b) i) k = RimArithmetic.transfer (Fintype.card N) k := by
  refine Eq.trans (Rim.independent v j0 tot radius m (target d) (routed r)
    (fun t => twoMenu (target d t)) (fun t => twoNeed _) C k) ?_
  rw [samples a tot _ k size]
  apply sum_congr rfl
  intro t _
  rw [mass]
  rfl
end

section
section
variable {J N X : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    {p : X → Path} {v : J → ℚ} {r : Routing J} {d : Targets J}
    (j0 : J) (a : Aligned d v r) (tot : ∑ j,v j=1)
    (m : SampleIndex → ℚ) (C : ∀ t,N → Center.Row p (target d t))
    (mass : ∀ t,m t * Center.total (C t)=scale (Fintype.card N))
include a tot mass


include j0
theorem twoBlockPrice {I : Type} (low : ∀ j,0≤v j) (pos : ∀ t,0 ≤ m t)
    (L : ∀ t,List (Blend I p (target d t))) (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target d t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ b ∈ A,0 ≤ b.1 ∧ 0 ≤ b.2)
    (e : ℚ) (small : e≤12) (size : Fintype.card N + A.length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw J), (m z.1 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool (C z.1),Blend.spin v (special z.1 :: L z.1)
        (fun y => if Center.suffix (routed r z.1) (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target d z.1) x y then 1 else 0)) ≤
      Signed.mix (A.map (feePad e))
        (positiveParts e (RimArithmetic.transfer (Fintype.card N))) 0 := by
  have zero (z : SampleIndex × (N → Rim.Draw J)) : 0 ≤ m z.1 * Rim.drawMass v z.2 :=
    mul_nonneg (pos _) (by unfold Rim.drawMass; apply prod_nonneg; intro i _; exact div_nonneg (low _) (by norm_num))
  exact Center.physicalNewton j0 v
    (fun z : SampleIndex × (N → Rim.Draw J) => twoMenu (target d z.1))
    (fun _ => twoNeed _) tot low (fun z => m z.1 * Rim.drawMass v z.2) zero
    (fun z => target d z.1) (fun z => routed r z.1)
    (fun z u => (z.2 u).1) (fun z u => (z.2 u).2) (fun z => C z.1)
    (fun z => L z.1) (fun z => bound z.1) (fun z => special z.1)
    A (fun z => commonRates z.1) rates e small _
    (fun k hk => sampleRate j0 a tot m C mass k (by omega))
end

variable {J N X : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    {p : X → Path} {v : J → ℚ} {r : Routing J} {d : Targets J}
    (j0 : J) (a : Aligned d v r) (tot : ∑ j,v j=1)
    (C : ∀ t,N → Center.Row p (target d t))
    (M : ℚ) (mass : ∀ t,(∏ i,(C t i).M)=M)
include a tot mass


include j0
theorem pricedMass {I : Type} (low : ∀ j,0 ≤ v j)
    (L : ∀ t,List (Blend I p (target d t))) (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target d t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ b ∈ A,0 ≤ b.1 ∧ 0 ≤ b.2)
    (e : ℚ) (small : e≤12) (size : Fintype.card N + A.length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw J), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool (C z.1),Blend.spin v (special z.1 :: L z.1)
        (fun y => if Center.suffix (routed r z.1) (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target d z.1) x y then 1 else 0)) ≤
      M * Signed.mix (A.map (feePad e))
        (positiveParts e (RimArithmetic.transfer (Fintype.card N))) 0 := by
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
  have cheap := twoBlockPrice j0 a tot m C full low
    (fun _ => div_nonneg (by unfold scale; positivity) pos.le) L bound special A commonRates rates e small size
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cheap pos.le)
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro z _
  conv_rhs => rw [←mul_assoc,←mul_assoc,show M * m z.1=scale 0 from mul_div_cancel₀ _ h]
end

section
variable {J N X : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    {p : X → Path} {v : J → ℚ} {r : Routing J} {d : Targets J}
    (j0 : J) (a : Aligned d v r) (tot : ∑ j,v j=1)
    (m : SampleIndex → ℚ) (C : ∀ t,N → Center.Row p (target d t))
    (mass : ∀ t,m t * Center.total (C t)=scale (Fintype.card N))
include a tot mass


include j0
theorem centersAlone (low : ∀ j,0≤v j) (pos : ∀ t,0 ≤ m t)
    (size : Fintype.card N ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw J), (m z.1 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool (C z.1),if Center.suffix (routed r z.1)
        (fun u => (z.2 u).1) (fun u => (z.2 u).2)
        p (target d z.1) x [] then (1:ℚ) else 0) ≤ RimArithmetic.transfer (Fintype.card N) 0 := by
  refine le_trans ?_ (sampleRate j0 a tot m C mass 0 size).le
  simp only [atRate,List.replicate_zero,Signed.mix]
  apply sum_le_sum
  intro z _
  simp only [mul_assoc,←mul_sum]
  have zero : 0 ≤ m z.1 * Rim.drawMass v z.2 :=
    mul_nonneg (pos _) (by unfold Rim.drawMass; apply prod_nonneg; intro i _; exact div_nonneg (low _) (by norm_num))
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero
  rw [mul_sum]
  exact Center.price (I:=Unit) v (routed r z.1) (twoMenu (target d z.1))
    (fun u => (z.2 u).1) (fun u => (z.2 u).2) (twoNeed _) low (C z.1) []
end

section
def futurePath (w : Path) (y z : List Bool) (b g : Bool) : Path :=
  let d (t : ℕ) :=
    if t < 36 then w.dir t else
    if t < 40 then y[t-36]?.getD false else
    if t < 44 then z[t-40]?.getD false else
    if t = 44 then b else if t = 45 then g else w.dir t
  ⟨fun n => Nat.rec (motive:=fun _ => Site) (w.site 0) (fun i x => step x (d i)) n,d,
    fun _ => rfl⟩

theorem firstFour (y : List Bool) (hy : y ∈ Tree.words 4) :
    [y[0]?.getD false,y[1]?.getD false,y[2]?.getD false,y[3]?.getD false] = y := by
  rw [memWords] at hy
  rcases y with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|t⟩⟩⟩⟩ <;> simp_all

theorem through36 (w : Path) (y z : List Bool) (b g : Bool) (t : ℕ) (ht : t ≤ 36) :
    (futurePath w y z b g).site t = w.site t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Path.follows,Path.follows,ih (by omega)]
    simp only [futurePath,if_pos (show t < 36 by omega)]

def futureRank (q : Vector11) (c : Col) (i j : UnitRank) : Ranks Vector11 :=
  ⟨Paths.ordinary,Paths.ordinary (Function.update (Function.update q 9 i) 10 j),
   fun d => PhysicalRanks.word d.2.2.1,PhysicalRanks.word c.2.2.1⟩

def futureTargets (w : Path) (q : Vector11) : Targets Vector11 where
  first y := futurePath w y [] false false
  second y z := futurePath w y z false false
  last y z c := futurePath w y z c.1 c.2.1
  rank _ _ c := futureRank q c 0 0
  early := fun y hy => firstFour y hy
  late := fun _ z hz => firstFour z hz
  guard₁ := fun _ _ _ => rfl
  guard₂ := fun _ _ _ => rfl
  goal := fun _ _ _ => rfl
  col := fun _ _ _ _ => rfl

def futureRouting (q : Vector11) : Routing Vector11 := fun _ _ => futureRank q

theorem futureAligned (w : Path) (q : Vector11) (v : Vector11 → ℚ)
    (one : ∑ p,v p = 1)
    (left : ∀ p a,v (Function.update p 9 a)=v p)
    (right : ∀ p a,v (Function.update p 10 a)=v p) :
    Aligned (futureTargets w q) v (futureRouting q) where
  front := fun y hy _ _ _ => firstFour y hy
  back := fun _ _ z hz _ => firstFour z hz
  helper := fun _ _ _ _ _ => weightedLaw v _ rfl one left right
  low := fun _ _ _ _ _ => rfl
  high := fun _ _ _ _ _ => rfl
  last := fun _ _ _ _ _ => rfl
  col := fun _ _ _ _ _ => rfl
end

variable {X N I : Type} [Fintype N] [DecidableEq N] {p : X → Path}
    (w : Path) (q : Vector11) (v : Vector11 → ℚ)

def futureCenters (C : N → Center.Row p w) (t : SampleIndex) (i : N) :
    Center.Row p (target (futureTargets w q) t) where
  pool := (C i).pool
  M := (C i).M
  cap := (C i).cap
  center := by
    intro x hx
    exact ((C i).center x hx).trans
      (through36 w t.1 t.2.1 t.2.2.1.1 t.2.2.1.2.1 36 le_rfl).symm

theorem physical (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w)
    (L : ∀ t,List (Blend I p (target (futureTargets w q) t)))
    (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target (futureTargets w q) t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ b ∈ A,0 ≤ b.1 ∧ 0 ≤ b.2)
    (size : Fintype.card N + A.length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw Vector11), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,Blend.spin v (special z.1 :: L z.1)
        (fun y => if Center.suffix (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target (futureTargets w q) z.1) x y then 1 else 0)) ≤
      (∏ i,(C i).M) * Signed.mix (A.map unspent)
        (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) 0 := by
  have h : feePad 0 = unspent := by funext a; simp [feePad,unspent]
  rw [←h]
  exact pricedMass q (futureAligned w q v tot left right) tot (futureCenters w q C)
    (∏ i,(C i).M) (fun _ => rfl) low L bound special A commonRates rates 0 (by decide) size
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
