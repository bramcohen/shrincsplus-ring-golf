import Uniform2754ChainRepairGapPacket
import Uniform2754ChainRepairGapPatch
import Uniform2754ChainRepairGapValues
import Uniform2754ChainRepairGapBox
import Uniform2754ChainRepairGapStems
import Uniform2754ChainRepairGapIncoming
import Uniform2754ChainRepairGapRoster
import Uniform2754ChainRepairGapCaps
import Uniform2754ChainRepairGapSweep
import Uniform2754ChainRepairGapWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
section
section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired Paired.Forest
variable {A : Fin n → Finset (Core k)} {j : ℕ} {M : Fin n → ℚ} {g : Fin n → Status}
    {d : Fin n → ℤ} {z : Fin n}

theorem Packet.changeTarget (p : Packet k A w j M g d z)
    (h : Paired.Forest.Prefix (j+1) w a) : Packet k A a j M g d z := by
  refine ⟨fun i => ?_,?_,p.unique,p.tag⟩
  · have f := p.stage i
    refine ⟨f.closed,f.size,?_,?_,?_⟩
    · rw [←h.1 _ le_rfl];exact f.live
    · rw [←h.1 0 (by omega)];exact f.virgin
    intro b l rad m eq
    obtain ⟨t,u,v,o,k⟩ := f.freed b l rad m eq
    refine ⟨t,u,v,fun y hy => ?_,k⟩
    unfold Released
    rw [←h.1 _ (by omega)]
    exact o y hy
  intro i b l rad m eq
  have e := ((p.stage i).freed b l rad m eq).2.1
  unfold releaseFrame
  rw [←h.1 _ (by omega),←h.2 _ (by omega)]
  exact p.priced i b l rad m eq

theorem samePrefix {t : ℕ} (u : Core k) (r : Ticket) (ht : t ≤ 44)
    (l : (draw k r).1.1=u.1) (e : ∀ i : Fin 44,i.val<t → (draw k r).1.2 i=u.2 i) :
    Paired.Forest.Prefix t (routeOf k u) (Event.path k r) := by
  have m : patchCore t u (draw k r).1=(draw k r).1 := by
    refine Prod.ext l.symm ?_
    funext i
    simp only [patchCore]
    split
    · exact (e i (by assumption)).symm
    rfl
  have f := patchPrefix t u (draw k r).1
  rw [m] at f
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · rw [f.1 i hi,drawSite _ _ _ (by omega)]
  rw [f.2 i hi,sameDir _ _ _ (by omega)]
  rfl
#print axioms Packet.changeTarget
#print axioms samePrefix
end Forest
end

section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Grouped
variable {j : ℕ} {I : Type} (S : Finset I) (L : I → Instance n j)

theorem localCover (P : Ticket → Bucket n → Prop) {c : ℚ} (hc : 1 ≤ c) (p : ℕ)
    (windows : ∀ t∈S,p ≤ need n (j+12) (L t).d.w.depth (L t).d.w.width)
    (represented : ∀ x b,P x b → ∃ t∈S,1 ≤ (L t).mult ∧ (L t).d.beginAt x b) :
    c^p * avg (fun x => probability (P x)) ≤ value S L c := by
  have swap {A : Type} [Fintype A] (f : I → A → ℚ) :
      avg (fun x => ∑ i∈S,f i x)=∑ i∈S,avg (f i) := by unfold avg;rw [sum_comm,sum_div]
  have h : avg (fun x => probability (fun b : Bucket n => P x b)) ≤
      ∑ t∈S,(L t).mult*avg (fun x => probability ((L t).d.beginAt x)) := by
    simp_rw [←avgTimes, ←swap]
    apply avgMono
    intro x
    unfold probability
    simp_rw [←avgTimes, ←swap]
    apply avgMono
    intro b
    have nn (t : I) (_ : t∈S) : 0 ≤ (L t).mult * Masks.ind ((L t).d.beginAt x b) :=
      mul_nonneg (L t).nn (by unfold Masks.ind;split <;> norm_num)
    by_cases he : P x b
    · obtain ⟨t,m,hv,hb⟩ := represented x b he
      exact le_trans (by simpa [Masks.ind,he,hb] using hv) (single_le_sum nn m)
    simpa [Masks.ind,he] using sum_nonneg nn
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c^p)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [mul_left_comm]
  unfold Plan.weight
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hc (windows t ht)) ?_) (L t).nn
  unfold avg
  exact div_nonneg (sum_nonneg fun _ _ => probNN _) (by positivity)

#print axioms localCover
end Grouped
namespace Forest
variable {j : ℕ} {i : Fin 63} {J : Type} (F : Roster n k j i J)
theorem regional (P : Ticket → Bucket n → Prop)
    (each : ∀ x h,P x h → lengthEvent j i k n h x) {c : ℚ} (hc : 1 ≤ c)
    (reach : ∀ x b,P x b → ∃ a∈F.H,(F.node a).Q x ∧ history (F.node a).A b) :
    c^(need n (j+12) F.w.depth F.w.width) * avg (fun x => probability (P x)) ≤
    Grouped.value univ (entry F) c := by
  apply Grouped.localCover univ (entry F) P hc _ (fun _ _ => le_rfl)
  intro x b g
  obtain ⟨a,m,p,q⟩ := reach x b g
  obtain ⟨y,hy,h⟩ := pieces j i k x b (each x b g)
  let z : Row F := ⟨(a,y,sideLists n j i k x y b),(record F ..).mpr ⟨m,hy,x,p,listed n j i k x y h⟩⟩
  exact ⟨z,mem_univ _,le_rfl,p,q,(F.node a).coherent x _ p (spec F z).2.2.choose_spec.1,
    h,follows n j i k x y h⟩

#print axioms regional
end Forest
end

section
section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paths
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {A : Family n}

def includeRank (A : Ticket → Prop) (V : Vector11 → Prop) (x : Ticket) :=
  A x ∧ V (splitRanks x.2).1

theorem markStable {f : Ticket → Prop} {V : Vector11 → Prop} {p t : ℕ}
    (g : stableUntil k p t f) : stableUntil k p t (includeRank f V) := by
  intro x b u
  refine ⟨g x b u.1,?_⟩
  have e : (draw k (Window.rewriteBits k (t-min 11 (t-p)) x b)).2.1 = (draw k x).2.1 := by
    rw [Window.rewriteBits,Equiv.apply_symm_apply]
  change V ((draw k _).2.1)
  rw [e]
  exact u.2

def viaRank (v : Incoming k n j r A) (d : Plan n k r j i y xs) (V : Fin n → Vector11 → Prop) (eq : d.A=fun a => includeRank (A a) (V a))
    {rates : Fin n → ℚ} (le : ∀ a,GapReceipt.tagRate j v.U v.C v.r v.d a ≤ rates a) : d.Source rates := by
  have hj := d.early
  let R := (v.U∪v.C)ᶜ
  have notin : ∀ a∈R,a∉v.U∪v.C := fun _ h => mem_compl.mp h
  exact {
    R:=R,U:=v.U,C:=v.C,time:=v.r,offset:=v.d,inner:=v.inner,
    full:=by intro a;unfold R;simp only [mem_union,mem_compl];tauto,
    left:=disjoint_left.mpr fun a m t => notin a t (mem_union_left _ m),
    right:=disjoint_left.mpr fun a m e => (mem_union.mp e).elim
      (fun t => notin a t (mem_union_right _ m)) (disjoint_left.mp v.separate m),
    valid:=fun a t => v.valid a (notin a t),
    site:=by rw [eq];exact fun a t x h => v.site a (notin a t) x h.1,
    unique:=fun a t => v.unique a (notin a t),
    stable:=by rw [eq];exact fun a t u l h => markStable (v.stable a (notin a t) u l (by omega)),
    untouched:=by
      intro a m
      rw [eq];dsimp only;rw [v.untouched a m]
      exact ⟨fun u => V a (splitRanks u).1,rfl⟩,
    center:=by rw [eq];exact fun a h x p => v.center a h x p.1,
    stay:=by rw [eq];exact fun a t u l h => markStable (v.stay a t u l (by omega)),
    priced:=le,positive:=fun a => (GapReceipt.tagPos _ _ _ _ _ _).trans (le a)}

#print axioms viaRank
end Forest
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired Paired.Forest Paths
variable {j b : ℕ} {i : Fin 63} {z : Core k}

theorem targetVisible (j b : ℕ) (z : Core k) (v : Vector11) :
    Exposed k (j+1) (targetCore j b z v) := by
  intro a h n x u hx
  refine ⟨⟨?_,?_⟩,?_⟩
  · refine Eq.trans ?_ hx.1.1
    exact Fin.ext (congrArg (fun q : Fin 64 => q.val%Event.width k) (Wide.owner x a u))
  · intro t e
    exact (Wide.before x a u (by omega : t.val<a) (by omega)).trans (hx.1.2 t e)
  change pin b v (splitRanks (Wide.replace x a u).2).1
  rw [Wide.ranks]
  exact hx.2

theorem ownerVisible (A : Finset (Core k)) (V : Vector11 → Prop) (h : Exposed k j (onCore k A)) :
    Exposed k j (ownerCore k A V) := by
  intro a p n x u hx
  refine ⟨h a p n x u hx.1,?_⟩
  change V (splitRanks (Wide.replace x a u).2).1
  rw [Wide.ranks]
  exact hx.2

theorem targetFrame (hj : j<44) {v : Vector11} (p : targetCore j b z v x) :
    firstFrame k x j=siblingFrame (routeOf k z) j := by
  have q := samePrefix z x hj p.1.1 p.1.2
  unfold firstFrame siblingFrame Sibling
  rw [q.1 j (by omega),q.2 j (by omega)]

theorem targetLoose {d : ℕ} (hd : b ≤ d) (v : Vector11) :
    loose d (targetCore j b z v) := by
  intro x y a e h
  have c : (draw k x).1=(draw k y).1 := congrArg (fun u => (draw k (u,x.2)).1) a
  refine ⟨by rw [←c];exact h.1,?_⟩
  intro t l
  exact (e t (by omega)).symm.trans (h.2 t l)

theorem ownerLoose {d : ℕ} (hd : b ≤ d) (A : Finset (Core k)) (v : Vector11) :
    loose d (ownerCore k A (pin b v)) := by
  intro x y a e h
  exact ⟨looseCore A d x y a e h.1,fun t l => (e t (by omega)).symm.trans (h.2 t l)⟩

variable {A : Fin n → Finset (Core k)} {M : Fin n → ℚ} {g : Fin n → Status}
    {d : Fin n → ℤ} {inner : Fin n}

def singleRoster (_p : Packet k A (routeOf k z) j M g d inner) (hj : j<26)
    (w : WindowPlan j i) (hw : w.depth ≤ 11) (b : ℕ) (s : Ranks (Fin n)) : Roster n k j i Unit where
  H := univ
  node _ := {
    Q := targetCore j b z s.2
    A := fun a => ownerCore k (A a) (ownerRank b s a)
    visible := targetVisible j b z s.2 
    vis := fun a => ownerVisible _ _ (visibleCore (_p.stage a).closed (_p.stage a).ceiling (by omega))
    coherent := fun _ _ hx hy => (targetFrame (by omega) hx).trans (targetFrame (by omega) hy).symm }
  w := w
  early := hj
  depth := hw

#check @singleRoster
def singleRate (p : Packet k A (routeOf k z) j M g d inner) (hj : j<26)
    (w : WindowPlan j i) (hw : w.depth ≤ 11) (b : ℕ) (s : Ranks (Fin n)) : Tariff (singleRoster p hj w hw b s) where
  rate _ := packetPrice j g d
  pos _ _ _ := GapReceipt.tagPos ..
  src u := by
    let F := singleRoster p hj w hw b s
    have h : targetCore j b z s.2 (target F u) := (spec F u).2.2.choose_spec.1
    let v := (p.changeTarget (samePrefix z _ (by omega) h.1.1 h.1.2)).actual (by omega)
    exact viaRank v (entry F u).d (ownerRank b s) rfl (fun _ => le_rfl)
#print axioms singleRate
end Forest
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired Paired.Forest Paths
variable {j b c : ℕ} {i : Fin 63} {z : Core k}
variable {A : Fin n → Finset (Core k)} {M : Fin n → ℚ} {g g₀ : Fin n → Status}
    {d : Fin n → ℤ} {inner : Fin n} {T : Finset (Fin n)}

theorem oneMass (a : Finset (Core k)) (V : Vector11 → Prop) :
    probability (ownerCore k a V) =
      probability (onCore k a)*probability (fun x : Ticket => V (draw k x).2.1) := by
  have e : probability (fun x : Ticket => V (draw k x).2.1) =
      probability (fun r : _root_.Alias29.Digest.Ranks => V (splitRanks r).1) := by
    change probability (fun x : Ticket => V (splitRanks x.2).1) = _
    unfold probability
    rw [avgProd (A:=_root_.Alias29.Digest.Route) (B:=_root_.Alias29.Digest.Ranks)]
    simp only [avgConst]
  rw [e]
  exact GapReceipt.rankFactor (onCore k a) (fun r => V (splitRanks r).1)
    (by rintro ⟨x,u⟩ ⟨y,v⟩ (h : x=y);subst y;rfl)

theorem singleMass (p : Packet k A (routeOf k z) j M g d inner) (hj : j<26)
    (w : WindowPlan j i) (hw : w.depth ≤ 11) (l : ℕ) (s : Ranks (Fin n)) :
    mass (singleRoster p hj w hw l s) () =
      volume j l z s * (probability (history (onCore k ∘ A))*2) := by
  change probability (targetCore j l z s.2) *
    probability (history (fun a => ownerCore k (A a) (ownerRank l s a))) * 2 = _
  rw [←volEq,historyProb,historyProb]
  simp only [oneMass,prod_mul_distrib,Function.comp_apply]
  ring

def partBase (k : Fin 3) (M : Fin n → ℚ) (j l : ℕ) (z : Core k) (s : Ranks (Fin n)) :=
  volume j l z s * (∏ a,M a / (Fintype.card (Core k):ℚ))

def partFee (k : Fin 3) (g₀ : Fin n → Status) (b c r h : ℕ) :=
  2*Envelope.coeff n (Envelope.rates (high b c g₀ r) (mid b c g₀ r) (recent b c g₀ r)) h*
    (degreeScale k.val (4*b+c+1)/2048)^h

theorem singleRoll (p : Packet k A (routeOf k z) (4*b+c) M g d inner) (hj : 4*b+c<26)
    (w : WindowPlan (4*b+c) i) (hw : w.depth ≤ 11) (l : ℕ) (s : Ranks (Fin n))
    (hc : c<4) (t : Change b c g₀ g T) (h : ℕ) :
    let F := singleRoster p hj w hw l s
    RawGroups.rollup F.H (scaled F (singleRate p hj w hw l s)) (mass F) h  ≤ 
      partBase k M (4*b+c) l z s * partFee k g₀ b c T.card h := by
  let F := singleRoster p hj w hw l s
  let q := degreeScale k.val (4*b+c+1)/2048
  have q0 : 0 ≤ q := div_nonneg ((show (0:ℚ) ≤ 1 by norm_num).trans (le_max_left ..)) (by norm_num)
  have e := p.moment hc t.count.1 t.count.2 t.all h q q0
  have pos : 0 ≤ volume (4*b+c) l z s := mul_nonneg (nonnegAvg _) (nonnegAvg _)
  dsimp only [RawGroups.rollup]
  rw [show F.H=({()} : Finset Unit) by change (univ : Finset Unit)=_;simp,sum_singleton]
  rw [singleMass]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left e (mul_nonneg pos (by norm_num : (0:ℚ) ≤ 2))).trans ?_)
  · change volume _ _ _ _ * (probability _*2) *
      orderedCost univ (fun a => packetPrice (4*b+c) g d a*q) h  ≤  _
    exact le_of_eq (by ring)
  unfold partBase partFee q
  exact le_of_eq (by ring)
#print axioms singleRoll
end Forest
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Forest
open Paired.Forest
variable {b c : ℕ} {i : Fin 63} {z : Core k}
variable {A : Fin n → Finset (Core k)} {M : Fin n → ℚ} {g g₀ : Fin n → Paired.Status}
section
variable {d : Fin n → ℤ} {inner : Fin n} {T : Finset (Fin n)}

theorem linearFactor (C : ℕ → ℚ) (t B m : ℕ) (p : ℚ) (n : ℕ) (W : ℕ → ℚ) (a : ℚ) :
    Grouped.linear C t B m p n (fun j => a*W j)=a*Grouped.linear C t B m p n W := by
  unfold Grouped.linear
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have e : (∑ j∈Icc 2 h,(AnyCut.count n h j:ℚ)*(a*W j)/Suffix.discount B t^(j-1)) =
      a*∑ j∈Icc 2 h,(AnyCut.count n h j:ℚ)*W j/Suffix.discount B t^(j-1) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

theorem singlePaid (p : Packet k A (routeOf k z) (4*b+c) M g d inner) (hj : 4*b+c<26)
    (w : WindowPlan (4*b+c) i) (hw : w.depth ≤ 11) (l : ℕ) (s : Paired.Ranks (Fin n))
    (hc : c<4) (t : Change b c g₀ g T)
    (lo : 29 ≤ n) (hi : n ≤ 73) {v : ℕ → ℕ} (cert : Plan.Projected n B v)
    (cut : 4*b+c+12 ≤ B) (pre : l ≤ B/4)
    {u : ℚ} {m : ℕ} (route : Route n (4*b+c+1) m u) (start : 4*b+c+1 ≤ m) (stop : m ≤ B)
    {D o R : ℚ} (hd : 1 ≤ D) (ho : 0 ≤ o) (hr : 0 ≤ R)
    (roll : ∀ h,partFee k g₀ b c T.card h  ≤  R * o^h)
    (Z : Scale) (zero : ∀ r,Z.V r 0=0) (W : ℕ → ℚ)
    (layout : ∀ h ≤ n,h≠1 → ∃ (J : Finset Layout) (x : ℚ),
      let F := singleRoster p hj w hw l s
      (∀ a,key F a∈J) ∧ 0 ≤ x ∧ 0<x^h ∧ R*cost F J D o x (Grouped.read Z h)/x^h  ≤  W h) :
    D^(need n (4*b+c+12) w.depth w.width) *
      avg (fun y => probability (fun h : Bucket n =>
        targetCore (4*b+c) l z s.2 y ∧ history (fun a => ownerCore k (A a) (ownerRank l s a)) h ∧
          lengthEvent (4*b+c) i k n h y))  ≤ 
      partBase k M (4*b+c) l z s *
        Grouped.linear (Coins.Integers.census v) (4*b+c+12) B m u n W := by
  let F := singleRoster p hj w hw l s
  let C := partBase k M (4*b+c) l z s
  have nn : 0 ≤ C := mul_nonneg (mul_nonneg (Paired.nonnegAvg _) (Paired.nonnegAvg _))
    (prod_nonneg fun a _ => div_nonneg ((Nat.cast_nonneg _).trans (p.stage a).mass) (by positivity))
  refine (regional F _ (fun _ _ e => e.2.2) hd
    (fun _ _ e => ⟨(),mem_univ _,e.1,e.2.1⟩)).trans ?_
  rw [←linearFactor]
  refine Grouped.projected univ (entry F) hd cert lo hi ?_ ?_ Z zero route start stop cut ?_
  · exact fun _ _ => targetLoose pre s.2
  · exact fun _ _ a => ownerLoose pre (A a) (fun i => s.1 i a)
  intro h hn nz
  obtain ⟨J,x,cover,hx,px,e⟩ := layout h hn nz
  refine (sweep F (singleRate p hj w hw l s) J cover hd ho (mul_nonneg nn hr) hx
    (fun a => (singleRoll p hj w hw l s hc t a).trans ?_) Z h px).trans ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (roll a) nn
  rw [mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left e nn
#print axioms singlePaid
end

variable {d : Fin n → ℤ} {inner : Fin n} {T : Finset (Fin n)}

theorem boundedCell (p : Packet k A (routeOf k z) (4*b+c) M g d inner) (hj : 4*b+c<26)
    (w : WindowPlan (4*b+c) i) (hw : w.depth  ≤  11) (l : ℕ) (s : Paired.Ranks (Fin n))
    (hc : c<4) (t : Change b c g₀ g T)
    (lo : 29  ≤  n) (hi : n  ≤  73) {v : ℕ → ℕ} (cert : Plan.Projected n B v)
    (cut : 4*b+c+12  ≤  B) (pre : l  ≤  B/4)
    {u : ℚ} {m : ℕ} (route : Route n (4*b+c+1) m u) (start : 4*b+c+1  ≤  m) (stop : m  ≤  B)
    {D o R : ℚ} (hd : 1  ≤  D) (ho : 0  ≤  o) (hr : 0  ≤  R)
    (roll : ∀ h,partFee k g₀ b c T.card h   ≤   R * o^h)
    (Z : Scale) (zero : ∀ r,Z.V r 0=0) (W : ℕ → ℚ)
    (layout : ∀ h  ≤  n,h≠1 → ∃ (J : Finset Layout) (x : ℚ),
      let F := singleRoster p hj w hw l s
      (∀ a,key F a∈J) ∧ 0  ≤  x ∧ 0<x^h ∧ R*cost F J D o x (Grouped.read Z h)/x^h   ≤   W h)
    {q : ℚ} (ceiling : Grouped.linear (Coins.Integers.census v) (4*b+c+12) B m u n W  ≤ 
      D^(need n (4*b+c+12) w.depth w.width)*q)
    (S : Fin n → Finset (Core k)) (fit : ∀ a,S a⊆A a) :
    ∑ a∈Fintype.piFinset S,fixedCell (4*b+c) l z s (lengthEvent (4*b+c) i) a  ≤ 
      (∏ a,M a)*q := by
  apply cellPrice _ _ _ _ _ _ A fit
  have e := singlePaid p hj w hw l s hc t lo hi cert cut pre route start stop hd ho hr
    roll Z zero W layout
  have nn : 0 ≤ partBase k M (4*b+c) l z s :=
    mul_nonneg (volPos ..).le
      (prod_nonneg fun a _ => div_nonneg ((Nat.cast_nonneg _).trans (p.stage a).mass) (by positivity))
  have h := e.trans (mul_le_mul_of_nonneg_left ceiling nn)
  rw [mul_left_comm] at h
  exact le_of_mul_le_mul_left h (pow_pos (by linarith : 0<D) _)
#print axioms boundedCell
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
