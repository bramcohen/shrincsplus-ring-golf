import Uniform2754HighSourceOrbitFirstRoleFallback
import Uniform2754HighSourceOrbitFirstRoleAll
import Uniform2754HighSourceOrbitFirstRoleCell
import Uniform2754HighSourceOrbitFirstRolePlan
import Uniform2754HighSourceOrbitFirstRoleProjection
import Uniform2754HighSourceOrbitFirstWeights
import Uniform2754HighSourceOrbitFirstFactor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 4200

section
section
set_option maxRecDepth 3200
section
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

def discount (B t : ℕ) : ℚ := 2^(B-(t+11))

theorem feeBound (t B l : ℕ) (bits : List Bool) :
    fee t (B+l) bits ≤ base t B / 2^bits.length := by
  unfold fee base
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))
    (by positivity)

theorem extraGlobal (t B l j : ℕ) :
    extra t (B+l) j * discount B t ≤ (2:ℚ)^j-1 :=
  le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
    (extraNN _ _ _)) (extraPaid _ _ _)

def plain (t B : ℕ) (S : Finset (Fin n)) (V : ℕ → Fin n → ℚ) :=
    1 + ∑ U∈pairs S,(∏ i∈U,V U.card i)/discount B t ^ (U.card-1)

theorem simple {S : Finset (Fin n)} {B : ℕ} {l j : Fin n → ℕ}
    (V : ℕ → Fin n → ℚ) (nn : ∀ r i,0 ≤ V r i)
    (gain : ∀ U∈pairs S, ∀ i∈U,((2:ℚ)^j i-1)^(U.card-1) ≤ (V U.card i)^U.card)
    {a : Fin n} (ha : a∈S) (mx : ∀ i∈S,extra t (B+l i) (j i) ≤ extra t (B+l a) (j a)) :
    (∏ i∈S.erase a,excess t (B+l i) (j i)) ≤ plain t B S V := by
  have pos : 0 < discount B t := by unfold discount;positivity
  have e (i : Fin n) : excess t (B+l i) (j i) = 1+extra t (B+l i) (j i) := by unfold extra;ring
  simp_rw [e]
  unfold plain
  refine noSingle (fun i => extraNN t (B+l i) (j i)) ha mx _
    (fun _ _ => div_nonneg (prod_nonneg fun i _ => nn _ i) (by positivity)) ?_
  intro U u
  let z := U.card-1
  have p (i : Fin n) (m : i∈U) :
      (extra t (B+l i) (j i))^z * (discount B t)^z ≤ (V U.card i)^U.card := by
    rw [←mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg (extraNN _ _ _) pos.le)
        (extraGlobal t B (l i) (j i)) z).trans (gain U u i m)
  have d := prod_le_prod (fun i _ => mul_nonneg (pow_nonneg (extraNN t (B+l i) (j i)) z)
    (pow_nonneg pos.le z)) p
  rw [prod_mul_distrib,prod_const,prod_pow,prod_pow] at d
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact d

def flat (r j : ℕ) : ℚ := 2^j-1

theorem flatOk (j r : ℕ) (high : 2≤r) : ((2:ℚ)^j-1)^(r-1) ≤ flat r j ^ r := by
  unfold flat
  cases j with
  | zero => rw [pow_zero,sub_self,zero_pow (by omega : r-1≠0),zero_pow (by omega : r≠0)]
  | succ j =>
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 1≤j+1 by omega)
    rw [pow_one] at h
    exact pow_le_pow_right₀ (by linarith) (by omega)
end Suffix
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {B a m : ℕ} {H : Ticket → Prop} {p : ℚ}
def fixed (k : Fin 3) (a m B : ℕ) (H : Ticket → Prop) (bs : List Bool)
    (b : Bucket n) (x : Ticket) := passed k b H a m x ∧ turns x B bs

def price (p : ℚ) (B m : ℕ) := p*2048/2^(min 11 (B-m))

theorem pathNN (h : Route n a m p) : 0 ≤ p := by
  induction h with
  | skip => exact zero_le_one
  | probe _ _ _ _ h => exact mul_nonneg h (by unfold gateRate;positivity)

theorem select (lo : 29 ≤ n) (hi : n ≤ 73)
    (e : Exposed k a H) (path : Route n a m p) (start : a ≤ m) (stop : m ≤ B)
    (l : B ≤ 44) (bs : List Bool) (len : B+bs.length=46)
    {A : Family n} {D : Fin n → Option Spot} {S : Finset (Fin n)} (used : S.Nonempty)
    (vis : ∀ i,Exposed k t (A i)) (time : ∀ i,t+stamp D i≤46)
    (hj : ∀ i,stamp D i≤11) (cut : t≤B)
    (v : Fin n → Role) (ok : ∀ i∈S,allowed B (v i))
    (V : ℕ → Fin n → ℚ) (nn : ∀ r i,0 ≤ V r i)
    (gain : ∀ U∈pairs S, ∀ i∈U,((2:ℚ)^stamp D i-1)^(U.card-1) ≤ (V U.card i)^U.card) :
    avg (fun x => probability (event k B (fixed k a m B H bs)
      (joint k B false (held k f t g A D) S v) x)) ≤
    (probability H / 2^bs.length * price p B m) *
    (probability (history (held k f t g A D)) *
      (base t B ^ S.card / ∏ i∈S,(2:ℚ)^(v i).bits.length) * plain t B S V) := by
  obtain ⟨i,u,mx⟩ := exists_max_image S (fun i => extra t (B+(v i).lag) (stamp D i)) used
  have auth (b : Bucket n) (y : Site) :
      atPin k (fixed k a m B H bs b) B y ≤
        probability H / 2^bs.length * price p B m / 2048 := by
    refine (projected b e lo hi path start stop bs len.le (by omega) y).trans ?_
    unfold price
    exact le_of_eq (by ring)
  have paid : 0 ≤ probability H / 2^bs.length * price p B m := by
    exact mul_nonneg (div_nonneg (probNN _) (by positivity))
      (div_nonneg (mul_nonneg (pathNN path) (by norm_num)) (by positivity))
  have res := pricedPhase (f:=f) (g:=g) (D:=D) v u vis time (hj i) cut
    (fun j b => (ok j b).2.1.le) (fixed k a m B H bs) paid (fun b y _ => auth b y)
  refine res.trans (mul_le_mul_of_nonneg_left ?_ paid)
  have each (i : Fin n) : 0 ≤ fee t (B+(v i).lag) (v i).bits := by unfold fee base;positivity
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (probNN _))
    (simple (t:=t) (B:=B) (l:=fun i => (v i).lag) (j:=stamp D) V nn gain u mx)
    (prod_nonneg fun _ _ => by unfold excess;positivity)
    (mul_nonneg (probNN _) (by unfold base;positivity))
  rw [←prod_const,←prod_div_distrib]
  exact prod_le_prod (fun i _ => each i) (fun i _ => feeBound _ _ _ _)
end AnyCut
end Suffix
end

section
set_option maxRecDepth 3000
section
section
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
def framed (k : Fin 3) (r : Ticket) (j : ℕ) (i : Fin 63) (y : ℤ)
    (xs : Demand n) (x : Ticket) (b : Bucket n) :=
  firstFrame k x j = firstFrame k r j ∧ incident n j i k x y xs b

theorem windowBill {q : ℚ} (hq : 1≤q) (w : WindowPlan j i)
    (P : Ticket → Bucket n → Prop)
    (shapeOk : ∀ x b,P x b → framed k r j i y xs x b) :
    q^(need n (j+12) w.depth w.width)*avg (fun x => probability (P x)) ≤
    ∑ s∈(slotsHere w.width w.depth).powerset, factor q w.width w.depth s *
      avg (fun x => probability (fun b => P x b ∧
        licensed (adjusted j i k r y w) (Event.tapes k b) (j+12) w.width s)) := by
  simp_rw [←Return.avgMultiple,←averageSum]
  apply avgMono
  intro x
  apply billExpand hq k (P x)
  intro b e
  obtain ⟨frame,v,_⟩ := shapeOk x b e
  unfold adjusted
  rw [←frame]
  exact central w.left w.inside w.right w.time w.space v

theorem terminalBill {q : ℚ} (hq : 1≤q) (w : WindowPlan j i) (cut : j+12≤36)
    (P : Ticket → Bucket n → Prop)
    (shapeOk : ∀ x b,P x b → framed k r j i y xs x b)
    {I : Finset Spot → Type} (U : ∀ s,Finset (I s))
    (C : ∀ s,I s → Cell n k (j+12))
    (cov : ∀ s⊆slotsHere w.width w.depth, ∀ x b,P x b →
      licensed (adjusted j i k r y w) (Event.tapes k b) (j+12) w.width s →
      ∃ d∈U s,(C s d).row (adjusted j i k r y w) w.width x b) :
    q^(need n (j+12) w.depth w.width)*avg (fun x => probability (P x)) ≤
    ∑ s∈(slotsHere w.width w.depth).powerset, factor q w.width w.depth s *
      ∑ d∈U s,(C s d).cost (adjusted j i k r y w) w.width := by
  refine (windowBill hq w P shapeOk).trans (sum_le_sum fun s u => ?_)
  apply mul_le_mul_of_nonneg_left _ (factorNN hq _ _ _)
  exact Cell.union cut (U s) (C s) _ (fun x b h => cov s (mem_powerset.mp u) x b h.1 h.2)
end Suffix
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
structure BatchPlan (n : ℕ) (k : Fin 3) (r : Ticket) (j : ℕ) (i : Fin 63)
    (y : ℤ) (xs : Demand n) where
  Q : Ticket → Prop
  A : Family n
  visibleQ : Exposed k (j+1) Q
  vis : ∀ i, Exposed k (j+1) (A i)
  pattern : xs∈choices n j i k r y
  cut : j+12≤36
  w : WindowPlan j i
  depth : w.depth≤11
  choosePay : ∀ (D : Fin n → Option Spot) (S : Finset (Fin n)) (v : Fin n → Role),
    Offers (j+12) D S v

namespace BatchPlan
variable (d : BatchPlan n k r j i y xs)
def beginAt (x : Ticket) (b : Bucket n) :=
  d.Q x ∧ history d.A b ∧ framed k r j i y xs x b

def permit (s : Finset Spot) (x : Ticket) (b : Bucket n) :=
  d.beginAt x b ∧ licensed (adjusted j i k r y d.w) (Event.tapes k b) (j+12) d.w.width s

def mask (x z : Ticket) := x.2=z.2

def ready (x : Ticket) (b : Bucket n) (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n) :=
  S.Nonempty ∧ essential k x b S ∧
  (∀ i∈S,legal (v i) ∧ attends k x (b i) (v i)) ∧
  history (held k (adjusted j i k r y d.w) (j+12) d.w.width
      (markedHistory d.A xs k r j) (schedule a)) b

theorem extract {b : Bucket n} (p : d.permit s x b) :
    ∃ (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n),d.ready x b S v a := by
  obtain ⟨⟨_,h,fr,piece,sh⟩,m⟩ := p
  obtain ⟨a,z⟩ := serve (earlier h fr sh) m
  have reg : Event.regular k b x := piece.1.1.1.1.1
  obtain ⟨S,v,e,u,hv⟩ := roles reg
  exact ⟨S,v,a,e,u,hv,z⟩

variable {S : Finset (Fin n)} {v : Fin n → Role} {a : ↥s ↪ Fin n} {b : Bucket n}
def make (sub : s⊆slotsHere d.w.width d.w.depth) (e : d.ready x b S v a) : Cell n k (j+12) where
  Q z := (d.Q z ∧ firstFrame k z j=firstFrame k r j) ∧ mask z x
  H l z := markedHistory d.A xs k r j l z ∧ (l∈S → mask z (b l))
  D := schedule a
  S := S
  v := v
  bs := readBits x 36 10
  pay := d.choosePay _ _ _
  someRole := e.1
  valid l u := (e.2.2.1 l u).1
  vis l := by
    have z := d.cut
    refine (freezePrimary d.pattern (by omega) d.vis l).both ?_
    exact exposedRank k _ (fun _ u => l∈S → u=(b l).2)
  time l := by
    have z := d.w.time
    have m := scheduleTime a sub l
    omega
  early l := (scheduleTime a sub l).trans d.depth
  target := by
    have z := d.cut
    refine ((d.visibleQ.both (frameStable (by omega) k r)).later (by omega)).both ?_
    exact exposedRank k _ (fun _ u => u=x.2)
  late := (readBitsOk x 36 10).1

theorem emitted (sub : s⊆slotsHere d.w.width d.w.depth) (e : d.ready x b S v a)
    (p : d.permit s x b) : (d.make sub e).row (adjusted j i k r y d.w) d.w.width x b := by
  refine ⟨⟨⟨⟨p.1.1,p.1.2.2.1⟩,rfl⟩,(readBitsOk x 36 10).2⟩,?_,?_⟩
  · intro l
    exact ⟨⟨(e.2.2.2 l).1,fun _ => rfl⟩,(e.2.2.2 l).2⟩
  exact fun l m => (e.2.2.1 l m).2
end BatchPlan
end Suffix
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
namespace BatchPlan
variable (d : BatchPlan n k r j i y xs)

theorem compact {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Z]
    (P : X → Y → Prop) (A : X → Y → Z → Prop) (ok : ∀ x y,P x y → ∃ z,A x y z) :
    ∃ U : Finset Z, (∀ x y,P x y → ∃ z∈U,A x y z) ∧
      ∀ z∈U,∃ x y,P x y ∧ A x y z := by
  let F := fun p : {p : X × Y // P p.1 p.2} => (ok _ _ p.property).choose
  refine ⟨univ.image F,?_,?_⟩
  · intro x y e
    let p : {p : X × Y // P p.1 p.2} := ⟨(x,y),e⟩
    exact ⟨F p,mem_image_of_mem F (mem_univ p),(ok x y e).choose_spec⟩
  intro z h
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  exact ⟨_,_,p.property,(ok _ _ p.property).choose_spec⟩

def actual (s : Finset Spot) (x : Ticket) (b : Bucket n) (c : Cell n k (j+12)) :=
    c.row (adjusted j i k r y d.w) d.w.width x b ∧
    ∃ (sub : s⊆slotsHere d.w.width d.w.depth)
      (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n)
      (e : d.ready x b S v a), c=d.make sub e

def applied (s : Finset Spot) (x : Ticket) (b : Bucket n) :=
  s⊆slotsHere d.w.width d.w.depth ∧ d.permit s x b

theorem printed (s : Finset Spot) (x : Ticket) (b : Bucket n) (u : d.applied s x b) :
    ∃ c,d.actual s x b c := by
  obtain ⟨S,v,a,e⟩ := d.extract u.2
  exact ⟨_,d.emitted u.1 e u.2,u.1,S,v,a,e,rfl⟩

def book (s : Finset Spot) : Finset (Cell n k (j+12)) :=
  (compact (d.applied s) (d.actual s) (d.printed s)).choose

theorem bookCover (s : Finset Spot) (sub : s⊆slotsHere d.w.width d.w.depth)
    (x : Ticket) (b : Bucket n) (p : d.permit s x b) :
    ∃ c∈d.book s,c.row (adjusted j i k r y d.w) d.w.width x b := by
  obtain ⟨c,v,m⟩ := (compact (d.applied s) (d.actual s) (d.printed s)).choose_spec.1 x b ⟨sub,p⟩
  exact ⟨c,v,m.1⟩

theorem bookActual (s : Finset Spot) (c : Cell n k (j+12)) (m : c∈d.book s) :
    ∃ x b,d.applied s x b ∧ d.actual s x b c :=
  (compact (d.applied s) (d.actual s) (d.printed s)).choose_spec.2 c m

def cost (q : ℚ) :=
  ∑ s∈(slotsHere d.w.width d.w.depth).powerset, factor q d.w.width d.w.depth s *
    ∑ c∈d.book s,c.cost (adjusted j i k r y d.w) d.w.width

theorem complete {q : ℚ} (hq : 1≤q) :
    q^(need n (j+12) d.w.depth d.w.width)*avg (fun x => probability (d.beginAt x)) ≤ d.cost q := by
  exact terminalBill (I:=fun _ => Cell n k (j+12)) hq d.w d.cut d.beginAt
    (fun _ _ h => h.2.2) d.book (fun _ c => c)
    (fun s sub x b e a => d.bookCover s sub x b ⟨e,a⟩)
end BatchPlan
end Suffix
end

section
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {B : ℕ}
def requiredAt (B : ℕ) : Probe → Prop
  | .last _ => True
  | .later t ys => B≤t ∧ t<44 ∧ ys.length=45-t
  | _ => False

theorem convert {q : Probe} (h : requiredAt B q) : service B q := by
  cases q with
  | early | cover => exact False.elim h
  | last => trivial
  | later => exact h.1

def claims (B : ℕ) (k : Fin 3) (r : Ticket) (b : Bucket n) (S : Finset (Fin n)) :=
  ∀ q,requiredAt B q → ∃ i∈S,probe k B r (b i) q

theorem claimsAll {b : Bucket n} (h : Event.regular k b r) : claims B k r b univ := by
  intro q e
  have d : collect k B r b q := by
    cases q with
    | early | cover => exact False.elim e
    | last i => exact (Masks.splitGuard _ _).mp h.2 i
    | later t ys =>
      obtain ⟨lo,hi,l⟩ := e
      exact (laterSome k B r b lo hi).mpr (h.1 _ hi) ys l
  obtain ⟨i,p⟩ := d
  exact ⟨i,mem_univ _,p⟩

def essential (B : ℕ) (k : Fin 3) (r : Ticket) (b : Bucket n) (S : Finset (Fin n)) :=
  claims B k r b S ∧ ∀ i∈S,∃ q,requiredAt B q ∧ probe k B r (b i) q ∧
      ∀ j∈S,probe k B r (b j) q → j=i

theorem minimal {b : Bucket n} (h : Event.regular k b r) :
    ∃ S : Finset (Fin n),S.Nonempty ∧ essential B k r b S := by
  let C := univ.filter (claims B k r b)
  have e : C.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,claimsAll h⟩⟩
  obtain ⟨S,p,least⟩ := exists_min_image C Finset.card e
  have u := (mem_filter.mp p).2
  obtain ⟨i,d,_⟩ := u (.last 0) trivial
  refine ⟨S,⟨i,d⟩,u,?_⟩
  intro j m
  have missing : ¬claims B k r b (S.erase j) := by
    intro z
    exact (not_le.mpr (card_erase_lt_of_mem m)) (least _ (mem_filter.mpr ⟨mem_univ _,z⟩))
  unfold claims at missing
  push Not at missing
  obtain ⟨q,hq,z⟩ := missing
  have one (l : Fin n) (a : l∈S) (f : probe k B r (b l) q) : l=j := by
    by_contra bad
    exact z _ (mem_erase.mpr ⟨bad,a⟩) f
  obtain ⟨l,a,f⟩ := u q hq
  exact ⟨q,hq,one l a f ▸ f,one⟩

theorem roles (l : B≤44) {b : Bucket n} (h : Event.regular k b r) :
    ∃ (S : Finset (Fin n)) (v : Fin n → Role),S.Nonempty ∧ essential B k r b S ∧
      ∀ i∈S,allowed B (v i) ∧ visit k B ⟨(Event.path k r).site B,false⟩ (v i) (b i) := by
  obtain ⟨S,m,e⟩ := minimal (B:=B) h
  have w (i : Fin n) : ∃ v,i∈S → allowed B v ∧ visit k B ⟨(Event.path k r).site B,false⟩ v (b i) := by
    by_cases a : i∈S
    · obtain ⟨q,u,p,_⟩ := e.2 i a
      obtain ⟨v,s⟩ := read l (byProbe l (convert u) p)
      exact ⟨v,fun _ => s⟩
    exact ⟨⟨0,0,[]⟩,fun z => (a z).elim⟩
  choose v hv using w
  exact ⟨S,v,m,e,hv⟩
end AnyCut
end Suffix
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {B a m : ℕ} {p : ℚ}

structure Chart (n : ℕ) (k : Fin 3) (a t B : ℕ) where
  H : Ticket → Prop
  A : Family n
  D : Fin n → Option Spot
  S : Finset (Fin n)
  v : Fin n → Role
  bs : List Bool
  target : Exposed k a H
  vis : ∀ i,Exposed k t (A i)
  clock : ∀ i,t+stamp D i≤46
  early : ∀ i,stamp D i≤11
  someRole : S.Nonempty
  valid : ∀ i∈S,allowed B (v i)
  len : B+bs.length=46

structure Scale where
  V : ℕ → ℕ → ℚ
  nn : ∀ r j,0 ≤ V r j
  gain : ∀ r j,2 ≤ r → r ≤ 73 → j ≤ 11 → ((2:ℚ)^j-1)^(r-1) ≤ (V r j)^r

def integerScale : Scale :=
  ⟨flat,fun r j => sub_nonneg.mpr (one_le_pow₀ (by norm_num)),
   fun r j h _ _ => flatOk j r h⟩

namespace Chart
variable (c : Chart n k a t B)

def row (f : FrameOf) (g : ℤ) (m : ℕ) :=
  event k B (fixed k a m B c.H c.bs)
    (joint k B false (held k f t g c.A c.D) c.S c.v)

def amount (f : FrameOf) (g : ℤ) (m : ℕ) (p : ℚ) (z : Scale) :=
    (probability c.H / 2^c.bs.length * price p B m) *
    (probability (history (held k f t g c.A c.D)) *
      (base t B ^ c.S.card / ∏ i∈c.S,(2:ℚ)^(c.v i).bits.length) *
       plain t B c.S (fun r i => z.V r (stamp c.D i)))

theorem onPath (z : Scale) (lo : 29 ≤ n) (hi : n ≤ 73)
    (path : Route n a m p) (start : a ≤ m) (stop : m ≤ B) (cut : t≤B) (l : B≤44) :
    avg (fun x => probability (c.row f g m x)) ≤ c.amount f g m p z := by
  refine select lo hi c.target path start stop l c.bs c.len c.someRole c.vis c.clock c.early
     cut c.v c.valid _ (fun r i => z.nn _ _) ?_
  intro U u i _
  exact z.gain _ _ (mem_filter.mp u).2
    ((card_le_univ U).trans ((Fintype.card_fin n).le.trans hi)) (c.early i)

theorem total (z : Scale) (lo : 29 ≤ n) (hi : n ≤ 73)
    (path : Route n a m p) (start : a ≤ m) (stop : m ≤ B) (cut : t≤B) (l : B≤44)
    (W : Finset (Chart n k a t B)) (P : Ticket → Bucket n → Prop)
    (cov : ∀ x b,P x b → ∃ c∈W,c.row f g m x b) :
    avg (fun x => probability (P x)) ≤ ∑ c∈W,c.amount f g m p z := by
  refine le_trans ?_ (sum_le_sum (s:=W) (fun c _ => c.onPath z lo hi path start stop cut l))
  rw [←averageSum]
  exact avgMono fun x => bucketUnion _ W (fun c => c.row f g m x) _
    (cov x) (fun _ _ => le_rfl)
end Chart
end AnyCut
end Suffix
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
structure Plan (n : ℕ) (k : Fin 3) (r : Ticket) (j : ℕ) (i : Fin 63)
    (y : ℤ) (xs : Demand n) where
  Q : Ticket → Prop
  A : Family n
  visibleQ : Exposed k (j+1) Q
  vis : ∀ i, Exposed k (j+1) (A i)
  pattern : xs∈choices n j i k r y
  early : j < 26
  w : WindowPlan j i
  depth : w.depth≤11
namespace Plan
variable (d : Plan n k r j i y xs) {B : ℕ}

def beginAt (x : Ticket) (b : Bucket n) :=
  d.Q x ∧ history d.A b ∧ framed k r j i y xs x b

def frame := adjusted j i k r y d.w

def permit (s : Finset Spot) (x : Ticket) (b : Bucket n) :=
  d.beginAt x b ∧ licensed d.frame (Event.tapes k b) (j+12) d.w.width s

def ready (B : ℕ) (x : Ticket) (b : Bucket n) (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n) :=
  S.Nonempty ∧ essential B k x b S ∧
  (∀ i∈S,allowed B (v i) ∧ visit k B ⟨(Event.path k x).site B,false⟩ (v i) (b i)) ∧
  history (held k d.frame (j+12) d.w.width
      (markedHistory d.A xs k r j) (schedule a)) b

theorem extract (l : B≤44) {b : Bucket n} (p : d.permit s x b) :
    ∃ (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n),d.ready B x b S v a := by
  obtain ⟨⟨_,h,fr,pc,sh⟩,m⟩ := p
  obtain ⟨a,z⟩ := serve (earlier h fr sh) m
  have reg : Event.regular k b x := pc.1.1.1.1.1
  obtain ⟨S,v,e,u,hv⟩ := roles l reg
  exact ⟨S,v,a,e,u,hv,z⟩

variable {S : Finset (Fin n)} {v : Fin n → Role} {a : ↥s ↪ Fin n} {b : Bucket n}
def make (l : B≤44) (sub : s⊆slotsHere d.w.width d.w.depth) (e : d.ready B x b S v a) :
    Chart n k (j+1) (j+12) B where
  H z := (d.Q z ∧ firstFrame k z j=firstFrame k r j) ∧ z.2=x.2
  A i z := markedHistory d.A xs k r j i z ∧ (i∈S → z.2=(b i).2)
  D := schedule a
  S := S
  v i := if i∈S then v i else ⟨0,0,[]⟩
  bs := readBits x B (46-B)
  someRole := e.1
  valid i u := by simpa only [if_pos u] using (e.2.2.1 i u).1
  vis i := by
    refine (freezePrimary d.pattern d.early d.vis i).both ?_
    exact exposedRank k _ (fun _ u => i∈S → u=(b i).2)
  clock i := by
    have z := d.w.time
    have m := scheduleTime a sub i
    omega
  early i := (scheduleTime a sub i).trans d.depth
  target := by
    have z := d.early
    refine (d.visibleQ.both (frameStable (by omega) k r)).both ?_
    exact exposedRank k _ (fun _ u => u=x.2)
  len := by rw [(readBitsOk _ _ _).1];omega

theorem emitted (l : B≤44) (sub : s⊆slotsHere d.w.width d.w.depth) (e : d.ready B x b S v a)
    (p : d.permit s x b) {m : ℕ} (stop : m ≤ B) :
    (d.make l sub e).row d.frame d.w.width m x b := by
  have reg : Event.regular k b x := p.1.2.2.2.1.1.1.1.1.1
  refine ⟨⟨⟨⟨⟨p.1.1,p.1.2.2.1⟩,rfl⟩,fun i _ h => reg.1 i (by omega)⟩,
    (readBitsOk x B (46-B)).2⟩,?_,?_⟩
  · intro i
    exact ⟨⟨(e.2.2.2 i).1,fun _ => rfl⟩,(e.2.2.2 i).2⟩
  intro i u
  change i∈S at u
  simpa only [make,if_pos u] using (e.2.2.1 i u).2
end Plan
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
