import Uniform2754OrdinaryHistoryProbePoolDistribution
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
section
section
section
section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance suffixProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
open RimArithmetic (Word)
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {T : List Rim.Label} {B : Finset Probe}

def residual (rho : Ranks J) (w : Path) (B : Finset Probe) (s : ℕ) (T : List Rim.Label)
    (d : Rim.Draw J) := (quietTotal rho w d B s T:ℚ)/2^(44-s)

def gate (rho : Ranks J) (w : Path) (B : Finset Probe) (c : PhysicalRanks.Column) : ℚ :=
  if cleared rho w B c then 1 else 0

omit [Fintype J] in
theorem gateMean : (∑ c,gate rho w B c)=(base w rho B:ℚ) := by
  unfold gate
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,base]
  refine congrArg (fun s : Finset PhysicalRanks.Column => (s.card:ℚ)) ?_
  ext c
  rw [mem_filter,mem_filter]
  rfl

theorem finalLaw (law : helperLaw v rho) (guard : ∀ q ∈ B,∀ i,Rim.future i q) :
    decoupled v rho 40 (residual rho w B 44 []) ((base w rho B:ℚ)/1020) := by
  have h : residual rho w B 44 [] = fun d => gate rho w B d.1 := by
    funext d
    rw [residual,quietLast w d rho B guard,gate]
    split <;> norm_num
  rw [h,←gateMean]
  exact guardIndependent law _

omit [Fintype J] in
theorem endValue (guard : ∀ q ∈ B,∀ i,Rim.future i q) (r : T.length=4) (d : Rim.Draw J) :
    residual rho w B 40 T d =
    wordValue w rho 40 T (four (rho.helper d.2) 40) (gate rho w B d.1) := by
  have q := quietBlock (rho:=rho) (L:=T) (t:=40) (i:=0)
    (x:=four rho.goal 40) (y:=four (rho.helper d.2) 40) w d guard (by decide) (by omega) []
    (by rw [r];exact readFour _ _ _)
  rw [List.append_nil,r,show 40+4=44 by decide,quietLast w d rho B guard] at q
  rw [residual,q,wordValue,liveAt,gate]
  split_ifs <;> norm_num

theorem firstLaw (law : helperLaw v rho) (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (r : T.length=4) :
    decoupled v rho 36 (residual rho w B 40 T)
      (affine (labeled w 40 T) (four rho.goal 40) ((base w rho B:ℚ)/1020)) := by
  have e := lateIndependent law (fun y c => wordValue w rho 40 T y (gate rho w B c))
  have a (y : Word) : (∑ c,wordValue w rho 40 T y (gate rho w B c))/1020 =
      wordValue w rho 40 T y ((base w rho B:ℚ)/1020) := by
    rw [←gateMean]
    simp only [wordValue,liveAt,←sum_div,sum_add_distrib,sum_const,card_univ,
      PhysicalRanks.cardColumn,nsmul_eq_mul,Nat.cast_ofNat]
    split <;> first | ring1 | (simp only [sum_const_zero]; ring)
  have h := funext (endValue (rho:=rho) (w:=w) guard r)
  rw [h]
  simp only [a] at e
  simp only [wordValue,avgAffine] at e
  exact e

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Word clears depart exits lose)
theorem hitsMean (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) :
    avg (fun y => if clears i p x y then 1 else 0) = (lose i p x:ℚ)/2025 := by
  unfold avg lose
  apply congrArg (·/(2025:ℚ))
  generalize RimArithmetic.words = L
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
    split <;> simp

theorem weightedMean (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) :
    avg (fun y => (depart i p x y:ℚ) + (if clears i p x y then (1:ℚ) else 0)*u) =
      ((exits i p x:ℚ) + (lose i p x:ℚ)*u)/2025 := by
  unfold avg lose exits
  apply congrArg (·/(2025:ℚ))
  generalize RimArithmetic.words = L
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,ih]
    split <;> push_cast <;> ring

def offRate (i : ℕ) (s : Rim.Glyph) (x : Word) :=
  (8*lose i [s] x + (if s.1 then 0 else 16200):ℚ)/32400
def onRate (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) :=
  (16200+2^i*(exits (i+1) p x:ℚ)+2^i*(lose (i+1) p x:ℚ)*u)/32400

theorem averageOff (i : ℕ) (s : Rim.Glyph) (x : Word) :
    avg (fun y => (if s.1 then (0:ℚ) else 1)/2 +
      (1/2)*(if clears i [s] x y then (1:ℚ) else 0)) = offRate i s x := by
  rw [avgLinear,hitsMean,offRate]
  split <;> ring

theorem averageOn (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) :
    avg (fun y => (1:ℚ)/2 + 2^i/16*((depart (i+1) p x y:ℚ) +
      (if clears (i+1) p x y then (1:ℚ) else 0)*u)) = onRate i p x u := by
  rw [avgLinear,weightedMean,onRate]
  ring

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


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

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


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

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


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

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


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

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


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

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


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

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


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

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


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

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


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

end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
