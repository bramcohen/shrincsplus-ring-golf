import Uniform2754OrdinaryHistoryProbePoolAverage
import Uniform2754OrdinaryHistoryProbeRimIndependent
import Uniform2754HighSourceRollingPulse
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
section
section
section
section
namespace Seam.Pool
open Uniform2754.HighSource
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Signed
theorem homogeneous (f : ℕ → ℚ) (r : ℚ) (k i : ℕ) :
    mix (List.replicate k (1,r)) f i =
      ∑ j ∈ range (k+1), (k.choose j:ℚ)*r^j*f (i+j) := by
  induction k generalizing i with
  | zero => simp [mix]
  | succ k ih =>
    rw [List.replicate_succ,mix,one_mul,ih,ih,mul_sum,
      sum_range_succ' (fun j => ((k+1).choose j:ℚ)*r^j*f (i+j)),

      sum_range_succ' (fun j => (k.choose j:ℚ)*r^j*f (i+j))]
    simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,one_mul,Nat.add_zero,
      Nat.choose_succ_succ,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    rw [sum_range_succ (fun j => (k.choose (j+1):ℚ)*r^(j+1)*f (i+(j+1)))]
    simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),Nat.cast_zero,zero_mul,add_zero]
    have t (j : ℕ) : r * ((k.choose j:ℚ)*r^j*f (i+1+j)) =
        (k.choose j:ℚ)*r^(j+1)*f (i+(j+1)) := by
      rw [show i+1+j=i+(j+1) by omega,pow_succ]
      ring
    simp_rw [t]
    ring

theorem invoice (T : Rolling.Table) (c k n : ℕ) (r s : ℚ) :
    Rolling.ordered T c (List.replicate k (1,r) ++ List.replicate n (1,s)) =
    ∑ i ∈ range (k+1), (k.choose i:ℚ)*r^i *
      ∑ j ∈ range (n+1), (n.choose j:ℚ)*s^j *
        ((i+j).factorial * T (Rolling.terminal c (i+j))) := by
  rw [Rolling.ordered,←nest,homogeneous]
  simp only [Nat.zero_add,homogeneous]

end Seam.Pool
end

namespace Seam.Pool
open Uniform2754.HighSource
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Signed

theorem invoiceAt (T : Rolling.Table) (c k n h : ℕ) (r s : ℚ) :
    mix (List.replicate k (1,r) ++ List.replicate n (1,s))
      (fun j => (j.factorial:ℚ) * T (Rolling.terminal c j)) h =
    ∑ i ∈ range (k+1), (k.choose i:ℚ)*r^i *
      ∑ j ∈ range (n+1), (n.choose j:ℚ)*s^j *
        ((h+i+j).factorial * T (Rolling.terminal c (h+i+j))) := by
  rw [←nest,homogeneous]
  simp only [homogeneous]

theorem orderedPrefix (T : Rolling.Table) (c k n : ℕ) (r s : ℚ) (L : List (ℚ × ℚ)) :
    Rolling.ordered T c (L ++ (List.replicate k (1,r) ++ List.replicate n (1,s))) =
    mix L (fun h =>
      ∑ i ∈ range (k+1), (k.choose i:ℚ)*r^i *
        ∑ j ∈ range (n+1), (n.choose j:ℚ)*s^j *
          ((h+i+j).factorial * T (Rolling.terminal c (h+i+j)))) 0 := by
  rw [Rolling.ordered,←nest]
  exact congrArg (fun f => mix L f 0) (funext fun h => invoiceAt T c k n h r s)

end Seam.Pool
end

namespace Seam.Pool
open Uniform2754.HighSource
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Signed

def linear (x y : ℚ) (a : ℚ × ℚ) := (a.1+a.2*x,a.2*y)
def transform (x y : ℚ) (f : ℕ → ℚ) (i : ℕ) :=
  mix (List.replicate i (x,y)) f 0

theorem transport (x y : ℚ) (f : ℕ → ℚ) (L : Rolling.Rates) :
    mix L (transform x y f) 0 = mix (L.map (linear x y)) f 0 := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    have step : mix [a] (transform x y f) = transform x y (mix [linear x y a] f) := by
      funext j
      unfold transform
      rw [slide]
      simp only [mix,linear,List.replicate_succ]
      ring
    rw [List.map_cons,←lastFirst,←lastFirst (linear x y a),←nest,←nest,step,ih]

def inverse (shift : ℚ) (F : ℕ → ℚ) := transform (shift-256) 256 F

theorem rebase (e : ℚ) (f : ℕ → ℚ) :
    inverse e (atRate radius f) = transform (e-2048) 2048 f := by
  funext i
  change mix (List.replicate i (e-256,256)) (transform (1-2048*radius) (2048*radius) f) 0 = _
  rw [transport,List.map_replicate]
  have t : linear (1-2048*radius) (2048*radius) (e-256,256) = (e-2048,2048) := by
    unfold linear radius
    ext <;> ring
  rw [t]
  rfl

theorem shifted (f : ℕ → ℚ) :
    inverse 12 (atRate radius f) = Seam.diff f := by
  rw [rebase,show (12:ℚ)-2048= -2036 by norm_num]
  rfl

def feePad (e : ℚ) (a : ℚ × ℚ) := (a.1+(12-e)*a.2,a.2)

theorem restore (e : ℚ) (L : Rolling.Rates) (f : ℕ → ℚ) :
    mix L (Seam.diff f) 0 =
      mix (L.map (feePad e)) (inverse e (atRate radius f)) 0 := by
  change mix L (transform (-2036) 2048 f) 0 = _
  rw [rebase,transport,transport,List.map_map]
  have t : linear (e-2048) 2048 ∘ feePad e = linear (-2036) 2048 := by
    funext a
    simp only [Function.comp_apply,feePad,linear]
    congr 1
    ring
  rw [t]

end Seam.Pool
end

namespace Seam.Pool
open Uniform2754.HighSource
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Signed

theorem coeffLe (e : ℚ) (L : Rolling.Rates) (low : Rolling.ok L) (small : e ≤ 12)
    (f G : ℕ → ℚ) (cap : ∀ i,i≤L.length → inverse e (atRate radius f) i ≤ G i) :
    mix L (Seam.diff f) 0 ≤ mix (L.map (feePad e)) G 0 := by
  rw [restore e]
  apply mixLe
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨add_nonneg (low b hb).1 (mul_nonneg (sub_nonneg.mpr small) (low b hb).2),
      (low b hb).2⟩
  · intro i _ hi
    exact cap i (by simpa using hi)

theorem mixAgree (L : Rolling.Rates) {f F : ℕ → ℚ} (n : ℕ)
    (eq : ∀ i,i≤n+L.length → f i = F i) : mix L f n=mix L F n := by
  induction L generalizing n with
  | nil => exact eq n (by simp)
  | cons a L ih =>
    simp only [List.length_cons] at eq
    rw [mix,mix,ih n (fun i h => eq i (by omega)),ih (n+1) (fun i h => eq i (by omega))]

def positiveParts (e : ℚ) (F : ℕ → ℚ) (j : ℕ) := max 0 (inverse e F j)

theorem positiveBound (e : ℚ) (L : Rolling.Rates) (low : Rolling.ok L) (small : e ≤ 12)
    (f F : ℕ → ℚ) (eq : ∀ i,i≤L.length → atRate radius f i = F i) :
    mix L (Seam.diff f) 0 ≤ mix (L.map (feePad e)) (positiveParts e F) 0 := by
  apply coeffLe _ _ low small
  intro i hi
  apply le_trans _ (le_max_right _ _)
  unfold inverse transform
  exact le_of_eq (mixAgree _ _ (fun j hj => eq j (by simpa using (show j ≤ i by simpa using hj).trans hi)))

theorem massBound (L : Rolling.Rates) (low : Rolling.ok L) (f F : ℕ → ℚ)
    (eq : ∀ i,i≤L.length → atRate radius f i = F i) :
    mix L (Seam.diff f) 0 ≤ mix (L.map unspent) (positiveParts 0 F) 0 := by
  have h : feePad 0 = unspent := by funext a; simp [feePad,unspent]
  rw [←h]
  exact positiveBound 0 L low (by norm_num) f F eq

end Seam.Pool
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Blend
local instance eqProbeOrdNewtonBlend : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X I : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)
variable {T : Type} [Fintype T]
theorem pooledSets (sets : T → Finset Probe) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (L : ∀ t,List (Blend I p (target t))) (bound : ∀ t,reserved (L t))
    (special : ∀ t,Blend I p (target t)) (U : T → Finset Probe)
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map fees=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (upper : ℕ → ℚ)
    (cap : ∀ j, j ≤ A.length → diff (fun i => ∑ t,m t *
      moment j0 v (recorded (target t) (ranks t) (sets t)) (U t) i) j ≤ upper j) :
    (∑ t,m t * realPrice v (ranks t) (sets t) (special t :: L t) (U t)) ≤ Signed.mix A upper 0 := by
  apply averagePrice A rates m pos _ (fun t => moment j0 v
      (recorded (target t) (ranks t) (sets t)) (U t)) _ upper cap
  intro t
  rw [←commonRates t]
  exact invoice j0 v (ranks t) (sets t) tot low (L t) (bound t) (special t) (U t)
end Blend

namespace Center
local instance eqProbeOrdNewtonPhysical : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ) (S : T → Finset Probe)

theorem physicalSets (need : ∀ t,∀ q ∈ S t,required q) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t))
    (L : ∀ t,List (Blend I p (target t))) (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (upper : ℕ → ℚ)
    (cap : ∀ k, k ≤ A.length → diff (fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) (S t))
        (rest (ranks t) (S t) (c t) (j t) (target t) b) i) k ≤ upper k) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.spin v (special t :: L t)
      (fun y => if suffix (ranks t) (c t) (j t) p (target t) x y then 1 else 0)) ≤ Signed.mix A upper 0 := by
  have h := Blend.pooledSets (T:=T × (N → Word)) j0 v (fun z => S z.1) tot low
    (fun z => m z.1 * total (C z.1)) (fun z => mul_nonneg (pos z.1) (totalLow (C z.1)))
    (fun z => target z.1) (fun z => ranks z.1) (fun z => L z.1) (fun z => bound z.1)
    (fun z => special z.1)
    (fun z => rest (ranks z.1) (S z.1) (c z.1) (j z.1) (target z.1) z.2)
    A (fun z => commonRates z.1) rates upper
    (fun k hk => by simp only [Fintype.sum_prod_type];exact cap k hk)
  rw [Fintype.sum_prod_type] at h
  apply le_trans _ h
  apply sum_le_sum
  intro t _
  apply le_trans (mul_le_mul_of_nonneg_left
    (price v (ranks t) (S t) (c t) (j t) (need t) low (C t) (special t :: L t)) (pos t))
  simp only [mul_sum,mul_assoc,le_refl]
end Center

end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Uniform2754.HighSource.Rolling

namespace Center
local instance eqProbeOrdNewtonFinal : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ) (S : T → Finset Probe)

theorem physicalNewton (need : ∀ t,∀ q ∈ S t,required q) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t))
    (L : ∀ t,List (Blend I p (target t))) (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (e : ℚ) (small : e≤12) (F : ℕ → ℚ)
    (exactValues : ∀ k,k≤A.length → atRate radius (fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) (S t))
        (rest (ranks t) (S t) (c t) (j t) (target t) b) i) k = F k) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.spin v (special t :: L t)
      (fun y => if suffix (ranks t) (c t) (j t) p (target t) x y then 1 else 0)) ≤
      Signed.mix (A.map (Pool.feePad e)) (Pool.positiveParts e F) 0 := by
  let f := fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) (S t))
        (rest (ranks t) (S t) (c t) (j t) (target t) b) i
  have h := physicalSets j0 v S need tot low m pos target ranks c j C L bound special A
    commonRates rates (diff f) (fun _ _ => le_rfl)
  exact h.trans (Pool.positiveBound e A rates small f F exactValues)

end Center
end Seam
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance indexProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {r : Routing J} {d : Targets J}

abbrev SampleIndex := ↥(Tree.words 4) × ↥(Tree.words 4) × Col × UnitRank × UnitRank
def target (d : Targets J) (t : SampleIndex) := d.last t.1 t.2.1 t.2.2.1
def routed (r : Routing J) (t : SampleIndex) :=
  r t.1 t.2.1 t.2.2.1 t.2.2.2.2 t.2.2.2.1

theorem groupedSamples {A B C D : Type} [Fintype B] [Fintype C] [Fintype D]
    (S : Finset A) (f : A → A → B → C → D → ℚ) :
    (∑ y∈S,∑z∈S,∑ c : B,∑j : C,∑i : D,f y z c j i) =
    ∑ t : ↥S × ↥S × B × C × D,f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  rw [Fintype.sum_prod_type,←sum_attach S]
  apply sum_congr rfl
  intro y _
  rw [Fintype.sum_prod_type,←sum_attach S]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]

theorem samples (a : Aligned d v r) (tot : ∑ j,v j=1) (n h : ℕ) (size : n+h≤78) :
    RimArithmetic.transfer n h =
    ∑ t : SampleIndex,scale n * Rim.paired (target d t) (twoMenu (target d t))
      (Rim.meanRate v (routed r t) (1/256) (target d t) n h) := by
  rw [pooledTarget a tot n h size]
  exact groupedSamples (Tree.words 4) (fun y z c j i =>
    scale n * Rim.paired (d.last y z c) (twoMenu (d.last y z c))
      (Rim.meanRate v (r y z c i j) (1/256) (d.last y z c) n h))

end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
