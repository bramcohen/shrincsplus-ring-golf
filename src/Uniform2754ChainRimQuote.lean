import Uniform2754ChainRimJoin
import Uniform2754ChainRimAges
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

abbrev Quote (U : Type) := (U → ℚ) → ℚ

/-- A finite sum of leaf calls. Repetition of the same leaf is allowed. -/
def FiniteQuote {U : Type} (f : Quote U) :=
  ∃ (I : Type) (L : Finset I) (w : I → ℚ) (x : I → U),
    ∀ g, f g = ∑ i ∈ L,w i * g (x i)

namespace FiniteQuote
variable {U V I : Type}

theorem leaf (x : U) : FiniteQuote (fun g => g x) :=
  ⟨Unit, {()}, fun _ => 1,fun _ => x,fun g => by simp⟩

theorem times {f : Quote U} (a : ℚ) (h : FiniteQuote f) :
    FiniteQuote (fun g => a * f g) := by
  obtain ⟨I,L,w,x,e⟩ := h
  exact ⟨I,L,fun i => a * w i,x,fun g => by simp only [e,mul_sum,mul_assoc]⟩

theorem byDiv {f : Quote U} (a : ℚ) (h : FiniteQuote f) :
    FiniteQuote (fun g => f g / a) := by
  simp_rw [div_eq_inv_mul]
  exact times _ h

theorem family (S : Finset I) (f : I → Quote U) (h : ∀ i,FiniteQuote (f i)) :
    FiniteQuote (fun g => ∑ i ∈ S,f i g) := by
  unfold FiniteQuote at h
  choose J T w x e using h
  refine ⟨Sigma J,S.sigma T,fun z => w z.1 z.2,fun z => x z.1 z.2,?_⟩
  intro g
  rw [sum_sigma]
  exact sum_congr rfl fun i _ => e i g

theorem bind {f : Quote U} (h : FiniteQuote f) (r : U → Quote V)
    (t : ∀ i,FiniteQuote (r i)) :
    FiniteQuote (fun g => f (fun i => r i g)) := by
  obtain ⟨I,L,w,x,e⟩ := h
  simp_rw [e]
  exact family L (fun j g => w j * r (x j) g) (fun j => times _ (t _))

theorem map {f : Quote U} (h : FiniteQuote f) (v : U → V) :
    FiniteQuote (fun g => f (fun i => g (v i))) :=
  bind h (fun i g => g (v i)) (fun _ => leaf _)

theorem score (rule : ℕ → ℕ → Move) (n h k : ℕ) :
    FiniteQuote (scList rule n h k) := by
  induction n generalizing h k with
  | zero => exact leaf []
  | succ n ih =>
    change FiniteQuote (fun g => scList rule (n+1) h k g)
    simp only [scList]
    by_cases hk : k = 0
    · simp only [if_pos hk];exact leaf []
    simp only [if_neg hk]
    cases rule h k with
    | stop => exact leaf []
    | draw =>
      exact family _ (fun v g => ((min v k : ℕ):ℚ)/k *
          scList rule n h (k-v) (fun l => g (v::l)))
        (fun v => times _ ((ih h (k-v)).map (v :: ·)))
    | split c =>
      by_cases hk' : k ≤ c*h <;> simp only [hk',↓reduceIte]
      · refine family _ (fun m g =>
          (if k ≤ m*h then g (List.replicate m h) else
          scList rule n (Wide.History2754.lower h) (k-m*h) (fun l => g (List.replicate m h ++ l))) / m.factorial)
          (fun m => byDiv _ ?_)
        by_cases z : k ≤ m*h <;> simp only [z,↓reduceIte]
        · exact leaf _
        exact (ih _ _).map _
      exact leaf []

theorem tickets (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) (n h k : ℕ) :
    FiniteQuote (stList J C rule n h k) := by
  induction n generalizing h k with
  | zero => exact leaf []
  | succ n ih =>
    change FiniteQuote (fun g => stList J C rule (n+1) h k g)
    simp only [stList]
    by_cases hk : k = 0
    · simp only [if_pos hk];exact leaf []
    simp only [if_neg hk]
    cases rule h k with
    | stop => exact leaf []
    | draw =>
      exact family _ (fun v g => ((min v k : ℕ):ℚ)/k *
          stList J C rule n h (k-v) (fun l => g (supportedAt J C v::l)))
        (fun v => times _ ((ih h (k-v)).map (supportedAt J C v :: ·)))
    | split c =>
      by_cases hk' : k ≤ c*h <;> simp only [hk',↓reduceIte]
      · refine family _ (fun m g =>
          (if k ≤ m*h then g (List.replicate m (supportedAt J C h)) else
          stList J C rule n (belowHeight J C h) (k-m*h) (fun l => g (List.replicate m (supportedAt J C h) ++ l))) / m.factorial)
          (fun m => byDiv _ ?_)
        by_cases z : k ≤ m*h <;> simp only [z,↓reduceIte]
        · exact leaf _
        exact (ih _ _).map _
      exact leaf []

theorem stack (J due : Fin 4 → ℕ) (rule : Fin 4 → ℕ → ℕ → Move) (n : ℕ) (ds : List (Fin 4)) :
    FiniteQuote (stackList J due rule n ds) := by
  induction ds with
  | nil => exact leaf []
  | cons d ds ih =>
    exact bind (tickets (J d) (catalogue d (J d)) (rule d) n
      (Draws.ceiling (J d) (catalogue d (J d))) (due d))
      (fun a g => stackList J due rule n ds fun b => g (a++b))
      (fun a => ih.map (a++·))

theorem fineMenu (q z total limit : ℕ) (v : Fin 4 → Prop)
    (rule : Rules) (n : ℕ) : FiniteQuote (fine q z total limit v rule n) := by
  unfold fine
  dsimp only
  split
  · split
    · exact tickets ..
    exact stack ..
  exact stack ..

end FiniteQuote
open Polynomial

variable {U V : Type}

def Tracks (f : Quote U) (F : U → ℚ[X]) (p : ℚ[X]) :=
  ∀ i, p.coeff i = f (fun x => (F x).coeff i)

theorem tracks_exists {f : Quote U} (h : FiniteQuote f) (F : U → ℚ[X]) :
    ∃ p,Tracks f F p := by
  obtain ⟨I,L,w,x,e⟩ := h
  refine ⟨∑ i ∈ L,C (w i) * F (x i),fun k => ?_⟩
  simp [e,finsetSum_coeff,coeff_C_mul]

theorem applyTracked {f : Quote U} {F : U → ℚ[X]} {p : ℚ[X]}
    (h : FiniteQuote f) (t : Tracks f F p) (W : ℚ[X] → ℚ)
    (lin : ∀ (I : Type) (L : Finset I) (w : I → ℚ) (G : I → ℚ[X]),
      W (∑ i ∈ L,C (w i) * G i) = ∑ i ∈ L,w i * W (G i)) :
    f (fun x => W (F x)) = W p := by
  obtain ⟨I,L,w,x,e⟩ := h
  have eq : p=∑ i ∈ L,C (w i) * F (x i) := by
    ext k
    simp [t k,e,finsetSum_coeff,coeff_C_mul]
  rw [eq,e,lin I L w (fun i => F (x i))]

theorem trackSum {f : Quote U} (h : FiniteQuote f) {I : Type} (L : Finset I)
    (F : U → I → ℚ) :
    f (fun x => ∑ i ∈ L,F x i) = ∑ i ∈ L,f (fun x => F x i) := by
  obtain ⟨J,T,w,x,e⟩ := h
  simp only [e,mul_sum]
  rw [sum_comm]

theorem combined {f : Quote U} {g : Quote V} {F : U → ℚ[X]} {G : V → ℚ[X]} {p t : ℚ[X]}
    (hf : FiniteQuote f) (hg : FiniteQuote g) (tp : Tracks f F p) (tt : Tracks g G t)
    (q N : ℕ) (K : ℕ → ℕ → ℚ) :
    f (fun x => g (fun y => maskedCost q N K (F x * G y))) = maskedCost q N K (p*t) := by
  have e (x : U) :
      g (fun y => maskedCost q N K (F x * G y)) = maskedCost q N K (F x * t) := by
    refine applyTracked hg tt (fun a => maskedCost q N K (F x*a)) ?_
    intro I L w G
    rw [mul_sum,maskedSum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm,maskedScale]
  simp_rw [e]
  refine applyTracked hf tp (fun a => maskedCost q N K (a*t)) ?_
  intro I L w F
  rw [sum_mul,maskedSum]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,maskedScale]
inductive Region
  | short
  | early
  | late
  deriving DecidableEq

def Region.left (b : Region) (d : ℕ) := if b=.early then 12<d else d≤12
def Region.right (b : Region) (e : ℕ) :=
  match b with
  | .short => e ≤ 12
  | .early => True
  | .late => 12 < e

def Region.padding (b : Region) := if b=.short then 0 else 13

abbrev Menu := Cards × List (Bool → ℚ)

def earlyPart (ctx : Context) (b : Region) (q r : ℕ) (x : Menu) : ℚ[X] :=
  if b.left x.2.length ∧ x.2.length ≤ q ∧ availableCards x.1 then
    leftLane q x.2.length r 1
      (Assignment.coeff (x.2.map (padded (earlyK ctx.load x.2.length b.padding))))
  else 0

def latePart (ctx : Context) (b : Region) (q s r : ℕ) (v : Cards) : ℚ[X] :=
  if b.right v.length ∧ v.length ≤ q ∧ availableCards v then
    rightLane q v.length s r 1 (duplex (finalRates ctx b.padding v.length v))
  else 0

def together (ctx : Context) (q : ℕ) (p : ℕ → ℚ[X]) (t : ℕ → ℕ → ℚ[X]) :=
  ∑ s ∈ range (ctx.extra+1), ∑ r ∈ range (q+1),
    maskedCost q ctx.common (kernelCost s ctx.extra ctx.dark ctx.recent ctx.active ctx.blocks)
      (p r*t s r)

theorem regionPrice (ctx : Context) (b : Region) (q : ℕ) (x : Menu) (v : Cards)
    (lim : ctx.common+ctx.extra ≤ q) :
    together ctx q (fun r => earlyPart ctx b q r x) (fun s r => latePart ctx b q s r v) =
      if b.left x.2.length ∧ b.right v.length then listPrice ctx x.1 v x.2 else 0 := by
  by_cases h : b.left x.2.length ∧ x.2.length ≤ q ∧ availableCards x.1
  case neg =>
    have e : (fun r => earlyPart ctx b q r x) = fun _ => 0 := by
      funext r; simp [earlyPart,h]
    rw [e]
    simp only [together,zero_mul,maskedCost,coeff_zero,sum_const_zero]
    split
    case isFalse => rfl
    rename_i a
    unfold listPrice
    dsimp only
    split
    case isFalse => rfl
    rename_i t
    have l : ctx.common < x.2.length := by
      have := a.1
      have := t.1
      have n : ¬x.2.length ≤ q := fun u => h ⟨a.1,u,t.1⟩
      omega
    simp [evaluate,feasible,not_le.mpr l]
  by_cases j : b.right v.length ∧ v.length ≤ q ∧ availableCards v
  case neg =>
    have e : (fun s r => latePart ctx b q s r v) = fun _ _ => 0 := by
      funext s r; simp [latePart,j]
    rw [e]
    simp only [together,mul_zero,maskedCost,coeff_zero,zero_mul,sum_const_zero]
    split
    case isFalse => rfl
    rename_i a
    unfold listPrice
    dsimp only
    split
    case isFalse => rfl
    rename_i t
    have l : ctx.common + ctx.extra < v.length := by
      have n : ¬v.length ≤ q := fun u => j ⟨a.2,u,t.2⟩
      omega
    simp [evaluate,feasible,not_le.mpr l]
  have a : earlyK ctx.load x.2.length b.padding = earlyK ctx.load x.2.length v.length := by
    have hl := h.1
    have hr := j.1
    cases b <;> simp [Region.left,Region.right,Region.padding,earlyK] at hl hr ⊢ <;>
      (first | omega | split_ifs <;> omega)
  have z : lateK ctx.load b.padding v.length = lateK ctx.load x.2.length v.length := by
    have hl := h.1
    have hr := j.1
    cases b <;> simp [Region.left,Region.right,Region.padding,lateK] at hl hr ⊢ <;>
      (first | omega | split_ifs <;> omega)
  have e : finalRates ctx b.padding v.length v = finalRates ctx x.2.length v.length v := by
    cases v <;> simp only [finalRates,z]
  simp only [if_pos (And.intro h.1 j.1),listPrice,if_pos (And.intro h.2.2 j.2.2),
    together,earlyPart,latePart,if_pos h,if_pos j,a,e]
  simpa only [one_mul] using (laneProduct q x.2.length v.length ctx.common ctx.extra
    ctx.dark ctx.recent ctx.active ctx.blocks
    (Assignment.coeff (x.2.map (padded (earlyK ctx.load x.2.length v.length))))
    (duplex (finalRates ctx x.2.length v.length v)) 1 1 lim h.2.1).symm

theorem splitRegions (ctx : Context) (q : ℕ) (x : Menu) (v : Cards)
    (lim : ctx.common+ctx.extra ≤ q) :
    listPrice ctx x.1 v x.2 =
      ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
        together ctx q (fun r => earlyPart ctx b q r x) (fun s r => latePart ctx b q s r v) := by
  simp_rw [regionPrice ctx _ q x v lim]
  simp [Region.left,Region.right]
  split_ifs <;> first | rfl | omega | simp_all

variable {f : Quote Menu} {g : Quote Cards}

theorem trackedTogether (ctx : Context) (b : Region) (q : ℕ)
    (hf : FiniteQuote f) (hg : FiniteQuote g)
    (p : ℕ → ℚ[X]) (t : ℕ → ℕ → ℚ[X])
    (tp : ∀ r, Tracks f (earlyPart ctx b q r) (p r))
    (tt : ∀ s r, Tracks g (latePart ctx b q s r) (t s r)) :
    f (fun x => g (fun v => together ctx q
      (fun r => earlyPart ctx b q r x) (fun s r => latePart ctx b q s r v))) =
      together ctx q p t := by
  unfold together
  simp_rw [trackSum hg,trackSum hf]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro r _
  exact combined hf hg (tp r) (tt s r) _ _ _

theorem allMenus (ctx : Context) (q : ℕ) (lim : ctx.common+ctx.extra ≤ q)
    (hf : FiniteQuote f) (hg : FiniteQuote g)
    (p : Region → ℕ → ℚ[X]) (t : Region → ℕ → ℕ → ℚ[X])
    (tp : ∀ b r, Tracks f (earlyPart ctx b q r) (p b r))
    (tt : ∀ b s r, Tracks g (latePart ctx b q s r) (t b s r)) :
    f (fun x => g (fun v => listPrice ctx x.1 v x.2)) =
      ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,together ctx q (p b) (t b) := by
  simp_rw [splitRegions ctx q _ _ lim,trackSum hg,trackSum hf]
  exact sum_congr rfl fun b _ => trackedTogether ctx b q hf hg _ _ (tp b) (tt b)
def earlyQuote (q withheldCount : ℕ) (debits : Fin 4 → ℕ)
    (d : Fin 4) (m : Mask) (s : Selection) : Quote Menu := fun g =>
  let z := Ordinary2754.cap q
  let F := fun shift ns => stackList (fun _ => 8) debits s.early s.fuel7
    (earlySlots m d [0,1,2,3]) fun a => g (a,input d shift ns a)
  scList s.first s.depth 254 (Ordinary2754.Second.need q z (28+d.val+1) 512 - withheldCount)
    (F false) +
  scList s.first s.depth 254 (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-withheldCount)
    (F true)

def lateQuote (q total limit : ℕ) (v : Mask) (s : Selection) : Quote Cards := fun g =>
  fine q (Ordinary2754.cap q) total limit (fun i => i ∈ v) s.late s.fuel8 fun l => g l.reverse

theorem earlyFinite (q h : ℕ) (debits : Fin 4 → ℕ) (d : Fin 4) (m : Mask) (s : Selection) :
    FiniteQuote (earlyQuote q h debits d m s) := by
  let z := Ordinary2754.cap q
  let k (b : Bool) := if b then 256-Wave.window q z (36-(28+d.val+1)) 256-q*2-h
    else Ordinary2754.Second.need q z (28+d.val+1) 512 - h
  let slots := earlySlots m d [0,1,2,3]
  let F (b : Bool) : Quote Menu := fun g => scList s.first s.depth 254 (k b)
    (fun ns => stackList (fun _ => 8) debits s.early s.fuel7 slots fun a => g (a,input d b ns a))
  have each (b : Bool) : FiniteQuote (F b) :=
    FiniteQuote.bind (FiniteQuote.score s.first s.depth 254 (k b))
      (fun ns g => stackList (fun _ => 8) debits s.early s.fuel7 slots fun a =>
        g (a,input d b ns a))
      (fun ns => (FiniteQuote.stack _ _ _ _ _).map (fun a => (a,input d b ns a)))
  have both := FiniteQuote.family ({false,true} : Finset Bool) F each
  simp only [Bool.false_eq_true,not_false_eq_true,mem_singleton,sum_insert,sum_singleton] at both
  exact both

theorem lateFinite (q n h : ℕ) (v : Mask) (s : Selection) :
    FiniteQuote (lateQuote q n h v s) :=
  (FiniteQuote.fineMenu q (Ordinary2754.cap q) n h (fun i => i ∈ v) s.late s.fuel8).map
    List.reverse

theorem billMenus (c : Cell) (q : ℕ) (d : Fin 4) (m v : Mask) (s : Selection)
    (lim : c.ctx.common+c.ctx.extra ≤ q)
    (p : Region → ℕ → ℚ[X]) (t : Region → ℕ → ℕ → ℚ[X])
    (tp : ∀ b r, Tracks (earlyQuote q c.withheldCount c.debits d m s) (earlyPart c.ctx b q r) (p b r))
    (tt : ∀ b a r, Tracks (lateQuote q c.ctx.load c.limit v s) (latePart c.ctx b q a r) (t b a r)) :
    c.bill q d m v s =
      ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,together c.ctx q (p b) (t b) :=
  allMenus c.ctx q lim (earlyFinite ..) (lateFinite ..) p t tp tt

