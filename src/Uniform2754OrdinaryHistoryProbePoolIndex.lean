import Uniform2754OrdinaryHistoryProbePoolTerms
import Uniform2754OrdinaryHistoryProbeRimIndependent
import Uniform2754OrdinaryHistoryProbeOrderedPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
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
#print axioms pooledSets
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
#print axioms physicalSets
end Center

end Seam
end

section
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

#print axioms physicalNewton
end Center
end Seam
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


section
section
section
section
local instance offProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
open RimArithmetic (Word clears)
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {B : Finset Probe} {i s t : ℕ} {u : ℚ} {z : Rim.Draw J → ℚ}

theorem readPoint (f : ℕ → ℕ) (s i : ℕ) (l : i<4) :
    (four f s)[i]?.getD 0=f (s+i) := by
  interval_cases i <;> rfl

theorem offValue (d : Rim.Draw J) (p : Rim.Label) (eq : s+i=t) (hi : i<4) :
    escapes rho d t p / 2 =
      (if (Rim.orient (w.dir t) p).1 then (0:ℚ) else 1)/2 +
      (1/2)*(if clears i [Rim.orient (w.dir t) p] (four rho.goal s)
        (four (rho.helper d.2) s) then (1:ℚ) else 0) := by
  subst t
  cases h : p.1 <;> by_cases q : rho.helper d.2 (s+i) < rho.goal (s+i) <;>
    norm_num [escapes,Rim.orient,clears,readPoint _ _ _ hi,h,q]

theorem offFee (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (p : Rim.Label) (L : List Rim.Label)
    (lo : 36 ≤ t) (hi : t < 44) (eq : s+i=t) (l : i<4)
    (law : decoupled v rho s z u) :
    Rim.quietFee v rho (Rim.side w lo hi.le (!(w.dir t))) (Rim.tags B t (p::L)) =
      offRate i (Rim.orient (w.dir t) p) (four rho.goal s) := by
  let r := Rim.orient (w.dir t) p
  let x := four rho.goal s
  let f : Word → ℚ := fun y => (if r.1 then (0:ℚ) else 1)/2 +
    (1/2)*(if clears i [r] x y then (1:ℚ) else 0)
  have h := law f (fun _ => 0)
  simp only [zero_mul,add_zero] at h
  rw [sideAverage v rho w guard lo hi p,←averageOff]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro d _
  rw [sideValue,if_neg (show (!w.dir t)≠w.dir t by cases w.dir t <;> decide)]
  exact congrArg (v d.2 / 1020 * ·) (offValue (w:=w) d p eq l)
end

local instance onProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
open RimArithmetic (Word clears depart)
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {B : Finset Probe} {i s t : ℕ} {u : ℚ} {L : List Rim.Label}

omit [Fintype J] in
theorem readLater (d : Rim.Draw J) (len : i+1+L.length=4) (eq : s+i=t) :
    reading rho d.2 (t+1) (i+1) L.length (four rho.goal s) (four (rho.helper d.2) s) := by
  intro k h
  have l : i+1+k < 4 := by omega
  rw [readPoint _ _ _ l,readPoint _ _ _ l,show t+1+k=s+(i+1+k) by omega]
  exact ⟨rfl,rfl⟩

omit [Fintype J] in
theorem onValue (d : Rim.Draw J) (T : List Rim.Label)
    (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (len : i+1+L.length=4) (eq : s+i=t) (lo : 36 ≤ s) (hi : s+4≤44) :
    (quietTotal rho w d B (t+1) (L++T):ℚ) / 2^(44-t) =
      (2:ℚ)^i/16 * ((depart (i+1) (labeled w (t+1) L) (four rho.goal s)
        (four (rho.helper d.2) s):ℚ) +
      (if clears (i+1) (labeled w (t+1) L) (four rho.goal s)
        (four (rho.helper d.2) s) then (1:ℚ) else 0)*residual rho w B (s+4) T d) := by
  have q := quietBlock (rho:=rho) (t:=t+1) (L:=L) w d guard (by omega) (by omega) T
    (readLater (rho:=rho) d len eq)
  rw [show t+1+L.length=s+4 by omega] at q
  rw [q,residual]
  have power : (2:ℚ)^(44-t)*2^i=16*2^(44-(s+4)) := by
    rw [←pow_add,show 44-t+i=4+(44-(s+4)) by omega,pow_add]
    norm_num
  have factor : (2:ℚ)^i/16=2^(44-(s+4))/2^(44-t) := by
    rw [div_eq_div_iff (by norm_num) (by positivity),mul_comm,power,mul_comm]
  rw [factor]
  split <;> push_cast <;> field_simp <;> ring
end

local instance nextFeeProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
open RimArithmetic (Word clears depart)
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {B : Finset Probe} {i s t : ℕ} {u : ℚ} {L T : List Rim.Label}

theorem onFee (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (p : Rim.Label) (len : i+1+L.length=4) (eq : s+i=t)
    (lo : 36 ≤ s) (hi : s+4≤44) (h₁ : 36 ≤ t) (h₂ : t < 44)
    (law : decoupled v rho s (residual rho w B (s+4) T) u) :
    Rim.quietFee v rho (Rim.side w h₁ h₂.le (w.dir t)) (Rim.tags B t (p::(L++T))) =
      onRate i (labeled w (t+1) L) (four rho.goal s) u := by
  let r := labeled w (t+1) L
  let x := four rho.goal s
  let f : Word → ℚ := fun y => 1/2 + (2:ℚ)^i/16 * (depart (i+1) r x y:ℚ)
  let g : Word → ℚ := fun y => (2:ℚ)^i/16 * (if clears (i+1) r x y then (1:ℚ) else 0)
  rw [sideAverage v rho w guard h₁ h₂ p,←averageOn]
  refine Eq.trans ?_ ((law f g).trans ?_)
  · apply sum_congr rfl
    intro d _
    rw [sideValue,if_pos rfl,onValue d T guard len eq lo hi]
    simp only [f,g,r,x]
    ring
  apply congrArg avg
  funext y
  simp only [f,g,r,x]
  ring

def bill (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) :=
  ((RimArithmetic.x i p x:ℚ) + (RimArithmetic.y i p x:ℚ) * u)/32400

theorem billStep (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) (a : Rim.Glyph) :
    bill i (a::p) x u = ((if a.2.1 then offRate i a x else 0) +
      (if a.2.2 then onRate i p x u else 0)) + bill (i+1) p x u := by
  unfold bill offRate onRate
  rw [RimArithmetic.x,RimArithmetic.y]
  split_ifs <;> push_cast <;> ring
end

section
local instance gainProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {B : Finset Probe} {i s t : ℕ} {u : ℚ} {L T : List Rim.Label}

theorem gainBlock (guard : ∀ q ∈ B,∀ i,Rim.future i q) (V : Rim.Span)
    (len : i+L.length=4) (eq : s+i=t) (lo : 36 ≤ s) (hi : s+4≤44)
    (law : decoupled v rho s (residual rho w B (s+4) T) u) :
    Rim.gains v rho w B V t (L++T) =
      bill i (labeled w t L) (four rho.goal s) u + Rim.gains v rho w B V (s+4) T := by
  induction L generalizing t i with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst i t
    simp [labeled,bill,RimArithmetic.x,RimArithmetic.y]
  | cons p L ih =>
    simp only [List.length_cons] at len
    have h₁ : 36 ≤ t := by omega
    have h₂ : t < 44 := by omega
    have length : i+1+L.length=4 := by omega
    rw [List.cons_append,Rim.gains,dif_pos (And.intro h₁ h₂.le),
      ih length (by omega),Rim.balance,offFee guard p (L++T) h₁ h₂ eq (by omega) law,
      onFee guard p length eq lo hi h₁ h₂ law,labeled,billStep]
    simp only [add_assoc]

theorem gainPrimary (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (V : Rim.Span) (len : L.length=4) (lo : 36 ≤ s) (hi : s+4≤44)
    (law : decoupled v rho s (residual rho w B (s+4) T) u) :
    Rim.gains v rho w B V s (L++T) =
      primary (labeled w s L) (four rho.goal s) u + Rim.gains v rho w B V (s+4) T := by
  exact gainBlock guard V (i:=0) (by omega) rfl lo hi law
end

section
local instance coordProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {B : Finset Probe}

def frameCenter (w : Path) (t : ℕ) (a : Rim.Message) (x : RimArithmetic.Word) (u : ℚ) :=
  affine (labeled w t a.program) x u

def frameGain (w : Path) (t A : ℕ) (a : Rim.Message) (x : RimArithmetic.Word) (u y : ℚ) :=
  ((A:ℚ)-a.count)/256+y+primary (labeled w t a.program) x u/256

theorem coordinates (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (law : helperLaw v rho) (a b : Rim.Message) (l : a.program.length=4) (r : b.program.length=4) :
    let e : Rim.Key := (Rim.join a b,B)
    let g := (base w rho B:ℚ)/1020
    let m := frameCenter w 40 b (four rho.goal 40) g
    let z := frameGain w 40 56 b (four rho.goal 40) g
      (((Rim.five rho w b.last B:ℚ)/1020)/256)
    Rim.centerCount v rho w e / 256 = frameCenter w 36 a (four rho.goal 36) m ∧
    Rim.score v rho w e / 256 = frameGain w 36 179 a (four rho.goal 36) m z := by
  dsimp only
  refine ⟨centerWord law guard l r _ rfl rfl,?_⟩
  have x := gainPrimary (w:=w) guard b.last l le_rfl (by decide) (firstLaw law guard r)
  have y := gainPrimary (w:=w) guard b.last r (by decide) (by decide) (finalLaw law guard)
  rw [List.append_nil] at y
  simp only [Rim.score,Rim.join,x,show 36+4=40 by decide,y,Rim.gains,Nat.cast_add,
    frameCenter,frameGain]
  ring
end

local instance sampleProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {rho sigma : Ranks J}
    {B : Finset Probe}

omit [Fintype J] in
theorem guardCongr (h : rho.last=sigma.last) (g : rho.column=sigma.column)
    (w : Path) (U : Rim.Span) :
    base w rho B = base w sigma B ∧ Rim.five rho w U B=Rim.five sigma w U B := by
  have e (z : Rim.StampKey w) (c : PhysicalRanks.Column) :
      Rim.atGuard rho w z c=Rim.atGuard sigma w z c := by
    funext q
    cases q <;> simp only [Rim.atGuard,h,g]
  constructor
  · simp only [base,h,g]
  simp only [Rim.five,Rim.available,Rim.blankCols,e]

abbrev UnitRank := Fin 2025
abbrev Col := PhysicalRanks.Column
abbrev Routing (J : Type) := List Bool → List Bool → Col → UnitRank → UnitRank → Ranks J

structure Aligned (d : Targets J) (v : J → ℚ)
    (r : List Bool → List Bool → Col → UnitRank → UnitRank → Ranks J) : Prop where
  front : ∀ y ∈ Seam.Tree.words 4,∀ z ∈ Seam.Tree.words 4,∀ c,bits (d.last y z c) 36 4=y
  back : ∀ y ∈ Seam.Tree.words 4,∀ z ∈ Seam.Tree.words 4,∀ c,bits (d.last y z c) 40 4=z
  helper : ∀ y z c i j,helperLaw v (r y z c i j)
  low : ∀ y z c i j,four (r y z c i j).goal 36=digitsLast i.val
  high : ∀ y z c i j,four (r y z c i j).goal 40=digitsLast j.val
  last : ∀ y z c i j,(r y z c i j).last=(d.rank y z c).last
  col : ∀ y z c i j,(r y z c i j).column=(d.rank y z c).column

def draw (y z : List Bool) (D E : Finset Probe) (c : Col) (B : Finset Probe)
    (i j : UnitRank) : FullDraw :=
  ⟨⟨y,D⟩,⟨⟨z,E⟩,(c,B),j⟩,i⟩

omit [Fintype J] in
theorem fullWeight (d : Targets J) (y z : List Bool) (D E : Finset Probe) (c : Col)
    (B : Finset Probe) (i j : UnitRank) :
    (d.domainLaw (fun _ => 0)).weight (draw y z D E c B i j) =
    (-1:ℚ)^D.card*((-1:ℚ)^E.card*((-1:ℚ)^B.card/1020)/32400)/32400 := rfl
end

section
section
local instance drawProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {r : Routing J} {d : Targets J}
    {y z : List Bool} {B : Finset Probe}

theorem actual (a : Aligned d v r) (hy : y ∈ Seam.Tree.words 4) (hz : z ∈ Seam.Tree.words 4)
    (D E : Finset Probe) (c : Col) (hb : B ∈ guardSet.powerset) (i j : UnitRank) :
    let w := d.last y z c
    let rho := r y z c i j
    let e := combined w D E B
    let f := d.domainLaw (fun _ => 0)
    Rim.centerCount v rho w e / 256 = f.center (draw y z D E c B i j) ∧
    Rim.score v rho w e / 256 = f.active (draw y z D E c B i j) := by
  let w := d.last y z c
  let x := Rim.half w 36 (fun _ => 0) D
  let q := Rim.half w 40 x.last E
  have guard : ∀ p ∈ B,∀ k,Rim.future k p := by
    intro p hp k
    obtain ⟨l,_,rfl⟩ := mem_image.mp ((mem_powerset.mp hb) hp)
    trivial
  have l : x.program.length=4 := Rim.compiledLength _ _ _ _ _
  have m : q.program.length=4 := Rim.compiledLength _ _ _ _ _
  have front : bits w 36 4=bits (d.first y) 36 4 := (a.front y hy z hz c).trans (d.early y hy).symm
  have back : bits w 40 4=bits (d.second y z) 40 4 :=
    (a.back y hy z hz c).trans (d.late y z hz).symm
  have u := coordinates (w:=w) guard (a.helper y z c i j) x q l m
  have g := guardCongr (B:=B) (a.last y z c i j) (a.col y z c i j) w q.last
  have ex : x=Rim.half (d.first y) 36 (fun _ => 0) D := bitsCompile front _ _
  have eq : q=Rim.half (d.second y z) 40 x.last E := bitsCompile back _ _
  simp only [frameCenter,frameGain,a.low,a.high,g.1,g.2] at u
  rw [bitsLabels (w:=w) (a:=d.first y) (t:=36) x.program (by rw [l];exact front),
      bitsLabels (w:=w) (a:=d.second y z) (t:=40) q.program (by rw [m];exact back)] at u
  generalize h : Rim.join x q = e at u
  rw [eq,ex] at u
  rw [←h] at u
  exact u
end

local instance enumProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

theorem regroup {Y Z U V C B I :Type} (W:Finset Y)(X :Finset Z)
    (D:Y→Finset U)(E:Y→Z→Finset V)(F:Finset C)(G:Finset B)(R:Finset I)
    (g:Y→Z→U→V→C→B→I→I→ℚ) :
    (∑ y∈W,∑u∈D y,∑z∈X,∑v∈E y z,∑c∈F,∑b∈G,∑j∈R,∑i∈R,g y z u v c b i j) =
    ∑ y∈W,∑z∈X,∑ c∈F,∑j∈R,∑i∈R,∑u∈D y,∑v∈E y z,∑b∈G,g y z u v c b i j := by
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp_rw [sum_comm (s:=G) (t:=R)]
  simp_rw [sum_comm (s:=E y z) (t:=F), sum_comm (s:=E y z) (t:=R)]
  simp_rw [sum_comm (s:=D y) (t:=F), sum_comm (s:=D y) (t:=R)]

theorem enumerate {J : Type} (d : Targets J) (g : FullDraw→ℚ) :
    (∑ x∈(d.domainLaw (fun _ => 0)).domain,g x) =
    ∑ y∈Tree.words 4,∑z∈Tree.words 4,∑ c : Col,∑j : UnitRank,∑i : UnitRank,
    ∑ D ∈ (stack (d.first y) 36 4).powerset,∑E ∈ (stack (d.second y z) 40 4).powerset,
    ∑ B ∈ guardSet.powerset,g (draw y z D E c B i j) := by
  simp only [Targets.domainLaw,blockFamily,selections,child,guardFamily,Finset.sum_sigma,Finset.sum_product]
  exact regroup (Tree.words 4) (Tree.words 4) (fun y => (stack (d.first y) 36 4).powerset)
    (fun y z => (stack (d.second y z) 40 4).powerset) univ guardSet.powerset univ
    (fun y z D E c B i j => g (draw y z D E c B i j))
end

section
local instance avgProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {r : Routing J} {d : Targets J}

def scale (n : ℕ) := 1/((32400:ℚ)^2*1020*256^n)

theorem pooledTarget (a : Aligned d v r) (tot : ∑ j,v j=1) (n h : ℕ) (size : n+h≤78) :
    RimArithmetic.transfer n h =
    ∑ y∈Tree.words 4,∑z∈Tree.words 4,∑ c : Col,∑j : UnitRank,∑i : UnitRank,
      scale n * Rim.paired (d.last y z c) (twoMenu (d.last y z c))
        (Rim.meanRate v (r y z c i j) (1/256) (d.last y z c) n h) := by
  rw [d.exact n h size,Family.power,enumerate]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [Rim.atRadius v _ tot,joined,bitsStack ((a.front y hy z hz c).trans (d.early y hy).symm),
    bitsStack ((a.back y hy z hz c).trans (d.late y z hz).symm)]
  simp only [mul_sum]
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro E _
  apply sum_congr rfl
  intro B hb
  have u := actual a hy hz D E c hb i j
  rw [fullWeight,←u.1,←u.2,Rim.numerator,scale,div_pow]
  ring
end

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
