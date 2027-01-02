import Uniform2754HighSourceOrbitFirstRoleCensus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3000
section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
open Paths
abbrev Rank := _root_.Alias29.Digest.Ranks
def agree (d : ℕ) (u v : Rank) :=
  ∀ i : Fin 11,i.val < d → (splitRanks u).1 i=(splitRanks v).1 i

def loose (d : ℕ) (P : Ticket → Prop) :=
  ∀ x y : Ticket,x.1=y.1 → agree d x.2 y.2 → P x → P y

def refresh (d : ℕ) (u v : Rank) : Rank :=
  splitRanks.symm ((fun i => if i.val < d then (splitRanks u).1 i else (splitRanks v).1 i),
    (splitRanks v).2)

theorem revertRank (d : ℕ) (u v : Rank) :
    refresh d (refresh d u v) (refresh d v u) = u := by
  apply splitRanks.injective
  simp only [refresh,Equiv.apply_symm_apply]
  refine Prod.ext ?_ rfl
  funext i
  by_cases e : i.val < d <;> simp [e]

def rerank (d : ℕ) (x : Ticket) (v : Rank) : Ticket := (x.1,refresh d x.2 v)

theorem agreeRefresh (d : ℕ) (x v : Rank) : agree d (refresh d x v) x := by
  intro i h
  unfold refresh
  rw [Equiv.apply_symm_apply]
  exact if_pos h

theorem looseEquiv {d : ℕ} {P : Ticket → Prop} (free : loose d P)
    (x y : Ticket) (e : x.1=y.1) (q : agree d x.2 y.2) : P x ↔ P y :=
  ⟨free x y e q, free y x e.symm (fun i h => (q i h).symm)⟩

theorem stable {d : ℕ} {P : Ticket → Prop} (free : loose d P) (x : Ticket) (v : Rank) :
    P (rerank d x v) ↔ P x := by
  unfold rerank
  apply looseEquiv free
  · rfl
  exact agreeRefresh d x.2 v

def exchange (d : ℕ) (x : Ticket × Rank) := (rerank d x.1 x.2,refresh d x.2 x.1.2)
theorem twice (d : ℕ) : Function.Involutive (exchange d) := by
  rintro ⟨⟨x,u⟩,v⟩
  simp only [exchange,rerank,revertRank]

theorem swapIntegral {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → ℚ) : avg (fun x => avg (f x)) = avg (fun z : X × Y => f z.1 z.2) := by
  unfold avg
  rw [←sum_div,div_div,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_comm]

theorem rankAverage {X : Type} [Fintype X] {P : X → Prop} {Y : Type} [Fintype Y]
    [Nonempty Y] (F : X → ℚ) (u : X × Y → X × Y)
    (back : Function.Involutive u) (keeps : ∀ z,P (u z).1 ↔ P z.1) :
    avg (fun x => Masks.ind (P x) * F x) =
    avg (fun x => Masks.ind (P x) * avg (fun y => F (u (x,y)).1)) := by
  let e : X × Y ≃ X × Y := back.toPerm
  have left : avg (fun x => Masks.ind (P x)*F x) =
      avg (fun z : X × Y => Masks.ind (P z.1)*F z.1) := by
    rw [←swapIntegral (fun x (_ : Y) => Masks.ind (P x)*F x)]
    simp_rw [avgConst]
  rw [left]
  simp_rw [←Return.avgMultiple]
  rw [swapIntegral]
  unfold avg
  rw [←Equiv.sum_comp e]
  exact congrArg (fun x : ℚ => x / _) (sum_congr rfl fun z _ => by
    change Masks.ind (P (u z).1) * F (u z).1 = _
    rw [keeps])

theorem redraw {d : ℕ} {P : Ticket → Prop} (free : loose d P) (F : Ticket → ℚ) :
    avg (fun x => Masks.ind (P x)*F x) =
      avg (fun x => Masks.ind (P x)*avg (fun v => F (rerank d x v))) :=
  rankAverage F (exchange d) (twice d) (fun z => stable free z.1 z.2)
#print axioms redraw
end AnyCut
end Suffix
end

section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
abbrev Population (n : ℕ) := Ticket × Bucket n
abbrev DrawRanks (n : ℕ) := Rank × (Fin n → Rank)

def rerankAll (d : ℕ) (p : Population n) (y : DrawRanks n) : Population n :=
  (rerank d p.1 y.1,fun i => rerank d (p.2 i) (y.2 i))

def tradeAll (d : ℕ) (p : Population n × DrawRanks n) : Population n × DrawRanks n :=
  (rerankAll d p.1 p.2,
   (refresh d p.2.1 p.1.1.2,fun i => refresh d (p.2.2 i) (p.1.2 i).2))

theorem tradeBack (d : ℕ) : Function.Involutive (tradeAll (n:=n) d) := by
  rintro ⟨⟨x,b⟩,⟨r,v⟩⟩
  simp only [tradeAll,rerankAll,rerank,revertRank]

def common (Q : Ticket → Prop) (A : Family n) (p : Population n) :=
  Q p.1 ∧ history A p.2

theorem commonMass (Q : Ticket → Prop) (A : Family n) :
    probability (common Q A) = probability Q * probability (history A) := by
  have fact (x : Ticket) (b : Bucket n) : Masks.ind (common Q A (x,b)) =
      Masks.ind (Q x) * Masks.ind (history A b) := by
    unfold common Masks.ind
    split_ifs <;> norm_num <;> tauto
  unfold probability
  rw [←swapIntegral (fun x b => Masks.ind (common Q A (x,b)))]
  simp_rw [fact,Return.avgMultiple]
  unfold avg
  rw [←sum_mul];ring

theorem commonStay {Q : Ticket → Prop} {A : Family n} {d : ℕ}
    (q : loose d Q) (a : ∀ i,loose d (A i)) (z : Population n × DrawRanks n) :
    common Q A (tradeAll d z).1 ↔ common Q A z.1 := by
  refine and_congr (stable q z.1.1 z.2.1) ?_
  exact forall_congr' fun i => stable (a i) (z.1.2 i) (z.2.2 i)

theorem refreshed {Q : Ticket → Prop} {A : Family n} {d : ℕ}
    (q : loose d Q) (a : ∀ i,loose d (A i)) (F : Population n → ℚ) {K : ℚ}
    (price : ∀ z, common Q A z → avg (fun v => F (rerankAll d z v)) ≤ K) :
    avg (fun z => Masks.ind (common Q A z)*F z) ≤ probability Q * probability (history A) * K := by
  rw [rankAverage F (tradeAll d) (tradeBack d) (commonStay q a),←commonMass,
    mul_comm (probability _),probability,←Return.avgMultiple]
  apply avgMono
  intro z
  by_cases m : common Q A z
  · rw [show Masks.ind (common Q A z)=1 by simp [Masks.ind,m],one_mul,mul_one]
    exact price z m
  simp only [Masks.ind,if_neg m,zero_mul,mul_zero,le_refl]
#print axioms refreshed
end AnyCut
end Suffix
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {a B : ℕ}
namespace Chart
def compatible (c : Chart n k a t B) (f : FrameOf) (g : ℤ) :=
  common c.H (held k f t g c.A c.D)
def weight (c : Chart n k a t B) : ℚ :=
  (1 / 2^c.bs.length) / ∏ i∈c.S,(2:ℚ)^(c.v i).bits.length
def rate (c : Chart n k a t B) (f : FrameOf) (g : ℤ) (z : Population n) :=
  Masks.ind (c.compatible f g z) * c.weight

theorem bareRate (c : Chart n k a t B) (f : FrameOf) (g : ℤ) :
    c.bare f g = avg (c.rate f g) := by
  have l : c.bare f g = probability (c.compatible f g) * c.weight := by
    rw [bare,compatible,commonMass,weight]
    ring
  rw [l,probability,mul_comm,←Return.avgMultiple]
  exact congrArg avg (funext fun z => mul_comm _ _)

theorem averageSum {X Y : Type} [Fintype X] (S : Finset Y) (F : Y → X → ℚ) :
    ∑ i∈S,avg (F i) = avg (fun x => ∑ i∈S,F i x) := by
  unfold avg
  rw [←sum_div,sum_comm]

theorem rateSum (W : Finset (Chart n k a t B)) (f : FrameOf) (g : ℤ)
    (P : Population n → Prop) (base : ∀ c∈W,∀ z, c.compatible f g z → P z) :
    (∑ c∈W,c.bare f g) = avg (fun z => Masks.ind (P z) * ∑ c∈W,c.rate f g z) := by
  simp_rw [bareRate]
  rw [averageSum W (fun c => c.rate f g)]
  apply congrArg avg
  funext z
  rw [mul_sum]
  refine sum_congr rfl fun c m => ?_
  by_cases h : c.compatible f g z
  · simp only [Masks.ind,if_pos (base c m z h),one_mul]
  simp only [rate,Masks.ind,if_neg h,zero_mul,mul_zero]
#print axioms rateSum
end Chart
end AnyCut
end Suffix
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {d : ℕ}

theorem samePath {x y : Ticket} (k : Fin 3) (e : x.1=y.1) :
    Event.path k x=Event.path k y := by
  rcases x with ⟨u,a⟩
  rcases y with ⟨v,b⟩
  change u=v at e
  subst u
  rfl

theorem freeHeld {A : Family n} (D : Fin n → Option Spot) (h : ∀ i,loose d (A i))
    (i : Fin n) : loose d (held k f t g A D i) := by
  intro x y e q u
  refine ⟨h i x y e q u.1,?_⟩
  intro z m
  unfold matched touched
  rw [←samePath k e]
  exact u.2 z m

theorem freeMarked {A : Family n} (xs : Demand n) (k : Fin 3) (r : Ticket)
    (j : ℕ) (h : ∀ i,loose d (A i)) (i : Fin n) : loose d (markedHistory A xs k r j i) := by
  intro x y e q u
  refine ⟨h i x y e q u.1,?_⟩
  intro z m eq
  unfold matchesAt
  rw [←samePath k e]
  exact u.2 z m eq

theorem freeTarget {Q : Ticket → Prop} (k : Fin 3) (r : Ticket) (j : ℕ)
    (h : loose d Q) : loose d (fun x => Q x ∧ firstFrame k x j=firstFrame k r j) := by
  intro x y e q u
  refine ⟨h x y e q u.1,?_⟩
  unfold firstFrame
  rw [←samePath k e]
  exact u.2

theorem digitEq {x y : Ticket} (q : agree d x.2 y.2) {i : ℕ} (h : i/4 < d) :
    Event.digits x i=Event.digits y i := by
  unfold Event.digits Paths.ordinary
  split
  next a => rw [q ⟨i/4,a⟩ h]
  rfl
#print axioms freeMarked
#print axioms digitEq
end AnyCut
end Suffix
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut.Plan
variable {j B : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

def target (x : Ticket) := d.Q x ∧ firstFrame k x j=firstFrame k r j
def helpers (a : ↥s ↪ Fin n) :=
  held k d.frame (j+12) d.w.width (markedHistory d.A xs k r j) (schedule a)
def baseMass (a : ↥s ↪ Fin n) :=
  probability d.target * probability (history (d.helpers a))

theorem admitted (a : ↥s ↪ Fin n) (U : Finset (Fin n))
    (c : Chart n k (j+1) (j+12) B) (m : c∈Chart.same (d.book s B) a U)
    (z : Population n) (e : c.compatible d.frame d.w.width z) :
    common d.target (d.helpers a) z := by
  obtain ⟨u,eq,_⟩ := mem_filter.mp m
  obtain ⟨x,b,_,_,l,sub,S,v,i,w,rfl⟩ := d.bookActual _ u
  refine ⟨e.1.1,?_⟩
  unfold helpers
  rw [←eq]
  exact fun i => ⟨(e.2 i).1.1,(e.2 i).2⟩

def bill (B : ℕ) (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :=
  ∑ c∈Chart.same (d.book s B) a U,c.rate d.frame d.w.width z

theorem rankBill {C : ℕ → ℚ} (h : loose (B/4) d.Q) (g : ∀ i,loose (B/4) (d.A i))
    (rate : ∀ (a : ↥s ↪ Fin n) (U : Finset (Fin n)) z,common d.target (d.helpers a) z →
      avg (fun v => d.bill B a U (rerankAll (B/4) z v)) ≤ C U.card * U.card.factorial) :
    Chart.enough (d.book s B) s d.frame d.w.width d.baseMass C := by
  intro a U
  rw [Chart.rateSum _ _ _ _ (d.admitted a U),baseMass,mul_assoc _ (C U.card)]
  exact refreshed (freeTarget k r j h) (freeHeld _ (freeMarked xs k r j g)) _ (rate a U)
#print axioms rankBill
end AnyCut.Plan
end Suffix
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {j B : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
abbrev Shape (n : ℕ) := List Bool × (Fin n → Role)
namespace Chart
def shape (c : Chart n k h t B) : Shape n := (c.bs,c.v)
theorem extShape {c e : Chart n k h t B}
    (hp : c.H=e.H) (ha : c.A=e.A) (hd : c.D=e.D) (hs : c.S=e.S)
    (hv : c.shape=e.shape) : c=e := by
  cases c; cases e
  simp only [shape,Prod.mk.injEq] at hv
  obtain ⟨_,_⟩ := hv
  congr
end Chart
namespace Plan
variable (d : Plan n k r j i y xs)
def selected (B : ℕ) (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :=
  (Chart.same (d.book s B) a U).filter fun c => c.compatible d.frame d.w.width z

theorem fixed (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n)
    (c : Chart n k (j+1) (j+12) B) (m : c∈d.selected B a U z) :
    c.H=(fun x => d.target x ∧ x.2=z.1.2) ∧
    c.A=(fun i x => markedHistory d.A xs k r j i x ∧ (i∈U → x.2=(z.2 i).2)) ∧
    c.D=schedule a ∧ c.S=U := by
  obtain ⟨p,e⟩ := mem_filter.mp m
  obtain ⟨u,eq,su⟩ := mem_filter.mp p
  refine ⟨?_,?_,eq,su⟩
  · obtain ⟨x,b,_,_,l,sub,S,v,i,w,rfl⟩ := d.bookActual _ u
    have ee : z.1.2=x.2 := e.1.2
    rw [ee]
    rfl
  obtain ⟨x,b,_,_,l,sub,S,v,i,w,rfl⟩ := d.bookActual _ u
  change S=U at su
  subst S
  funext t q
  apply propext
  refine and_congr Iff.rfl ?_
  have ee : t∈U → (z.2 t).2=(b t).2 := (e.2 t).1.2
  exact ⟨fun a h => (a h).trans (ee h).symm,fun a h => (a h).trans (ee h)⟩

theorem unique (B : ℕ) (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :
    Set.InjOn (fun c : Chart n k (j+1) (j+12) B => c.shape) (d.selected B a U z : Set (Chart n k (j+1) (j+12) B)) := by
  intro c u e v hv
  obtain ⟨ch,ca,cd,cs⟩ := d.fixed a U z c u
  obtain ⟨eh,ea,ed,es⟩ := d.fixed a U z e v
  exact Chart.extShape (ch.trans eh.symm) (ca.trans ea.symm) (cd.trans ed.symm)
    (cs.trans es.symm) hv

def cost (U : Finset (Fin n)) (z : Shape n) : ℚ :=
  (1 / 2^z.1.length) / ∏ i∈U,(2:ℚ)^(z.2 i).bits.length

def emitting (B : ℕ) (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :=
  (d.selected B a U z).image Chart.shape

theorem shaped (B : ℕ) (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :
    d.bill B a U z = ∑ e∈d.emitting B a U z,cost U e := by
  rw [emitting,sum_image (d.unique B a U z),selected,sum_filter,bill]
  refine sum_congr rfl fun c m => ?_
  have hs : c.S=U := (mem_filter.mp m).2.2
  simp only [Chart.rate,Chart.weight,hs,Masks.ind,ite_mul,zero_mul,one_mul,cost,Chart.shape]
#print axioms shaped
end Plan
end AnyCut
end Suffix
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
open Paths
def sameLate (d : ℕ) (u v : Rank) :=
  (splitRanks u).2=(splitRanks v).2 ∧
    ∀ i : Fin 11,d ≤ i.val → (splitRanks u).1 i=(splitRanks v).1 i

theorem sameRefresh (d : ℕ) (u v : Rank) : sameLate d (refresh d u v) v := by
  unfold sameLate refresh
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,fun i h => if_neg (not_lt.mpr h)⟩

def possible (k : Fin 3) (B : ℕ) (U : Finset (Fin n)) (v : DrawRanks n) (e : Shape n) :=
  ∃ (x : Ticket) (b : Bucket n), essential B k x b U ∧
    sameLate (B/4) x.2 v.1 ∧ e.1=readBits x B (46-B) ∧
    (∀ i∈U,sameLate (B/4) (b i).2 (v.2 i) ∧ allowed B (e.2 i) ∧
      visit k B ⟨(Event.path k x).site B,false⟩ (e.2 i) (b i)) ∧
    ∀ i∉U,e.2 i=⟨0,0,[]⟩
namespace Plan
variable {j B : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)
theorem occurs (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) (v : DrawRanks n)
    {e : Shape n} (m : e∈d.emitting B a U (rerankAll (B/4) z v)) :
    possible k B U v e := by
  obtain ⟨c,h,rfl⟩ := mem_image.mp m
  obtain ⟨p,q⟩ := mem_filter.mp h
  obtain ⟨u,_,su⟩ := mem_filter.mp p
  obtain ⟨x,b,_,_,l,sub,S,w,i,t,rfl⟩ := d.bookActual _ u
  change S=U at su
  subst S
  refine ⟨x,b,t.2.1,?_,rfl,?_,?_⟩
  · have eq : refresh (B/4) z.1.2 v.1=x.2 := q.1.2
    rw [←eq]
    exact sameRefresh _ _ _
  · intro j h
    have eq : refresh (B/4) (z.2 j).2 (v.2 j)=(b j).2 := (q.2 j).1.2 h
    refine ⟨?_,?_⟩
    · rw [←eq]
      exact sameRefresh _ _ _
    simpa only [Chart.shape,make,if_pos h] using t.2.2.1 j h
  intro j h
  simp only [Chart.shape,make,if_neg h]

def ceiling (n : ℕ) (k : Fin 3) (B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ W : DrawRanks n → Finset (Shape n),
  (∀ v,∀ e∈W v,possible k B U v e) →
  avg (fun v => ∑ e∈W v,cost U e) ≤ C U.card * U.card.factorial

theorem censusPrice {C : ℕ → ℚ} (h : loose (B/4) d.Q) (g : ∀ i,loose (B/4) (d.A i))
    (rate : ceiling n k B C) (s : Finset Spot) (z : Scale) (zero : ∀ r,z.V r 0=0)
    (m : ℕ) {p : ℚ} (pos : 0 ≤ p) :
    d.gate s B m p z ≤ (∑ a : ↥s ↪ Fin n,d.baseMass a) * totalCensus n (j+12) B m p z s C := by
  apply d.priced z zero m pos
  apply d.rankBill h g
  intro a U w _
  simp_rw [shaped]
  exact rate U _ (fun v _ => d.occurs a U w v)
#print axioms censusPrice
end Plan
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
