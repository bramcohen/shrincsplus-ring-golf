import Uniform2754HighSourceOrbitFirstRoleCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

def event (k : Fin 3) (B : ℕ) (Q : Bucket n → Ticket → Prop) (J : Site → Bucket n → Prop)
    (x : Ticket) (b : Bucket n) := Q b x ∧ J ((Event.path k x).site B) b

theorem phase (B : ℕ) (Q : Bucket n → Ticket → Prop) (J : Site → Bucket n → Prop)
    {p : ℚ} (cap : ∀ b y, J y b → atPin k (Q b) B y ≤ p) :
    avg (fun x => probability (event k B Q J x)) ≤ p * ∑ y,probability (J y) := by
  unfold probability
  rw [Paired.swapAvg (fun x b => Masks.ind (event k B Q J x b)),
    ←Return.avgSeries,←Return.avgMultiple]
  apply avgMono
  intro b
  have z (x : Ticket) : Masks.ind (event k B Q J x b) =
      Masks.ind (Q b x) * Masks.ind (J ((Event.path k x).site B) b) := by
    unfold event Masks.ind
    split_ifs <;> first | norm_num | tauto
    all_goals tauto
  simp_rw [z]
  rw [cutSum k (Q b) B (fun y => Masks.ind (J y b)),mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases h : J y b
  · simpa [Masks.ind,h] using cap b y h
  simp [Masks.ind,h]

theorem pricedPhase {B : ℕ} {A : Family n} {D : Fin n → Option Spot}
    {S : Finset (Fin n)} (v : Fin n → Role) {a : Fin n} (ha : a∈S)
    (vis : ∀ i,Exposed k t (A i)) (time : ∀ i,t+stamp D i≤46)
    (hj : stamp D a≤11) (cut : t≤B)
    (endTime : ∀ i∈S,B+(v i).lag+(v i).bits.length≤46)
    (Q : Bucket n → Ticket → Prop) {p : ℚ} (nn : 0 ≤ p)
    (cap : ∀ b y,joint k B false (held k f t g A D) S v y b → atPin k (Q b) B y ≤ p/2048) :
    avg (fun x => probability (event k B Q
      (joint k B false (held k f t g A D) S v) x)) ≤
    p * (probability (history (held k f t g A D)) * (∏ i∈S,fee t (B+(v i).lag) (v i).bits) *
      ∏ i∈S.erase a,excess t (B+(v i).lag) (stamp D i)) := by
  refine (phase B Q _ cap).trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (jointPrice false v ha (stamp D)
    (fun i _ => freeze D vis time i) hj cut endTime) nn

#print axioms pricedPhase
end Suffix
end

section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

def flip (t : ℕ) (x : Ticket) := Wide.replace (n:=1) x t (fun _ => !(Event.turn x t))

theorem flipAt (ht : t<46) (x : Ticket) : Event.turn (flip t x) t= !(Event.turn x t) := by
  change (Wide.draw (flip t x)).2.1 ⟨t,ht⟩=_
  simp only [flip,Wide.replace,Equiv.apply_symm_apply,dif_pos (show t≤t ∧ t<t+1 by omega)]

theorem flipTwice (ht : t<46) : Function.Involutive (flip t) := by
  intro x
  apply Wide.draw.injective
  change Wide.draw (Wide.replace (n:=1) (flip t x) t (fun _ => !(Event.turn (flip t x) t)))=_
  rw [flipAt ht,Bool.not_not]
  simp only [flip,Wide.replace,Equiv.apply_symm_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  by_cases z : t ≤ i.val ∧ i.val<t+1
  · simp only [dif_pos z]
    change Event.turn x t=Event.turn x i.val
    rw [show t=i.val by omega]
  simp only [dif_neg z]

theorem endFlip (ht : t<46) (k : Fin 3) (x : Ticket) :
    (Event.path k (flip t x)).site (t+1) = Sibling (Event.path k x) t := by
  rw [Path.follows,Sibling]
  exact congrArg₂ step (Wide.start k x t _ le_rfl ht.le) (flipAt ht x)

theorem alternatePin {H : Ticket → Prop} {a : ℕ} (v : Exposed k a H)
    (lo : a≤t) (ht : t<46) (s : Site) :
    probability (fun x => H x ∧ Sibling (Event.path k x) t=s) ≤
      probability H * (1/2^(min 11 (t+1-a))) := by
  refine le_trans ?_ (pointAfter v (show a≤t+1 by omega) (by omega) s)
  let e : Ticket ≃ Ticket := (flipTwice ht).toPerm
  have eq (P : Ticket → Prop) : probability P=probability (fun x => P (flip t x)) := by
    unfold probability avg
    rw [←Equiv.sum_comp e]
    rfl
  rw [eq (fun x => H x ∧ (Event.path k x).site (t+1)=s)]
  refine probMono fun x u => ⟨v t lo 1 x _ u.1,?_⟩
  rw [endFlip ht]
  exact u.2
#print axioms alternatePin
end Suffix
end

section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

variable {a : ℕ}
def places (p : Tapes (Fin n)) (s : Site) (a t : ℕ) :=
  Wave.localKnown p ⟨s,false⟩ (t+1) (t+1-a) 0 (size (t+1-a)) ∪
    univ.image (fun i => step (p.pos i t) (!(p.dir i t)))

def quoteSites (n a t : ℕ) := Wave.window n (firstU n) (46-(t+1)) (2^(t+1-a)) + n

theorem placesCap (p : Tapes (Fin n)) (s : Site) (a : ℕ) (ht : t<44)
    (lo : 29 ≤ n) (hi : n≤73) : (places p s a t).card ≤ quoteSites n a t := by
  have z := Wave.Cyclic.spanFirst p ⟨s,false⟩ (forecast n lo (by omega)).valid
    (allBooks n lo hi) (46-(t+1)) (by omega) (t+1-a) 0 (2^(t+1-a))
  rw [show 46-(46-(t+1))=t+1 by omega] at z
  simp only [Nat.cast_pow,Nat.cast_ofNat] at z
  refine (card_union_le _ _).trans (Nat.add_le_add z (card_image_le.trans ?_))
  simp

theorem validPlace {b : Bucket n} (earlier : a≤t) (ht : t<44) (s : Site)
    (start : (Event.path k x).site a=s) (e : Event.valid k b x t) :
    Sibling (Event.path k x) t ∈ places (Event.tapes k b) s a t := by
  rcases e with joined | ⟨i,z,_⟩
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [show 46-(t+1)=45-t by omega]
      exact joined
    let w := Event.path k (flip t x)
    have eq : w.site a=s := (Wide.start k x t _ earlier (by omega : a≤46)).trans start
    have endEq : w.site (a+(t+1-a))=Sibling (Event.path k x) t := by
      rw [show a+(t+1-a)=t+1 by omega]
      exact endFlip (by omega) _ _
    have z := tapeReach w.site w.dir w.follows a (t+1-a)
    rw [eq,endEq] at z
    obtain ⟨l,u,v,h⟩ := z
    refine ⟨l,u,by omega,?_⟩
    simp only [FrameOf.atSite,Geometry.same,Geometry.orient,Bool.false_eq_true,if_false] at h ⊢
    omega
  exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,z⟩)

theorem stepBound (b : Bucket n) {H : Ticket → Prop} (v : Exposed k a H)
    (earlier : a≤t) (ht : t<44) (lo : 29 ≤ n) (hi : n≤73) :
    probability (fun x => H x ∧ Event.valid k b x t) ≤
    probability H * (quoteSites n a t / 2^(min 11 (t+1-a))) := by
  let w := (quoteSites n a t:ℚ)/2^(min 11 (t+1-a))
  rw [←atPinSum k _ a,←atPinSum k H a,sum_mul]
  refine sum_le_sum fun s _ => ?_
  let P := fun x => H x ∧ (Event.path k x).site a=s
  let D := places (Event.tapes k b) s a t
  have m := v.both (exposedSite k (by omega : a≤46) s)
  let u := probability P * (1/2^(min 11 (t+1-a)))
  refine le_trans (bucketUnion _ D (fun y x => P x ∧ Sibling (Event.path k x) t=y)
    (fun _ => u) ?_ (fun y _ => alternatePin m earlier (by omega) y)) ?_
  · intro x e
    exact ⟨_,validPlace earlier ht s e.2 e.1.2,⟨e.1.1,e.2⟩,rfl⟩
  rw [sum_const,nsmul_eq_mul]
  have z : 0 ≤ u := mul_nonneg (probNN _) (by positivity)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (placesCap _ s a ht lo hi)) z).trans ?_
  change (quoteSites n a t:ℚ) * (probability P * _) ≤ probability P * _
  exact le_of_eq (by ring)
#print axioms stepBound
end Suffix
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

variable {a m : ℕ} {H : Ticket → Prop}
def passed (k : Fin 3) (b : Bucket n) (H : Ticket → Prop) (a m : ℕ) (x : Ticket) :=
  H x ∧ ∀ u,a ≤ u → u  <  m → Event.valid k b x u

theorem passedExposed (b : Bucket n) (e : Exposed k a H) (lo : a  ≤  m) (hi : m ≤ 44) :
    Exposed k m (passed k b H a m) := by
  intro v hv p y bits u
  refine ⟨e v (lo.trans hv) p y bits u.1,?_⟩
  intro z l h
  have eq : Sibling (Event.path k (Wide.replace y v bits)) z=Sibling (Event.path k y) z := by
    unfold Sibling
    rw [Wide.start k y v bits (by omega : z ≤ v) (by omega)]
    exact congrArg (step _) (congrArg Bool.not (Wide.before y v bits (t:=z) (by omega) (by omega)))
  unfold Event.valid Valid GoodSend Event.digits
  rw [eq,Wide.ranks]
  exact u.2 z l h

def gateRate (n a t : ℕ) : ℚ := quoteSites n a t / 2^(min 11 (t+1-a))

inductive Route (n a : ℕ) : ℕ → ℚ → Prop
  | skip {m : ℕ} (h : a  ≤  m) : Route n a m 1
  | probe {i t : ℕ} {r : ℚ} (prev : Route n a i r) (l : a  ≤  i) (e : i ≤ t) (u : t < 44) :
      Route n a (t+1) (r*gateRate n i t)

theorem routeUpper (b : Bucket n) (e : Exposed k a H) (lo : 29  ≤  n) (hi : n ≤ 73)
    {r : ℚ} (h : Route n a m r) :
    probability (passed k b H a m)  ≤  probability H * r := by
  induction h with
  | skip => rw [mul_one];exact probMono fun _ z => z.1
  | @probe i t r prev l q ht ih =>
    have s := stepBound b (passedExposed b e l (by omega)) q ht lo hi
    refine le_trans (probMono ?_) (s.trans ?_)
    · intro x z
      exact ⟨⟨z.1,fun j u v => z.2 j u (by omega)⟩,z.2 t (by omega) (by omega)⟩
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (by positivity)

theorem projected (b : Bucket n) (e : Exposed k a H) (lo : 29  ≤  n) (hi : n ≤ 73)
    {r : ℚ} (h : Route n a m r) (start : a  ≤  m) {B : ℕ}
    (stop : m ≤ B) (bs : List Bool) (len : B+bs.length ≤ 46)
    (time : m ≤ 44) (y : Site) :
    atPin k (fun x => passed k b H a m x ∧ turns x B bs) B y  ≤ 
      probability H * r * (1/2^(min 11 (B-m))) / 2^bs.length := by
  have w := eachWord (c:=B) (passedExposed b e start time) y bs len
  have eq : atPin k (fun x => passed k b H a m x ∧ turns x B bs) B y =
      probability (word k (passed k b H a m) B y bs) := by
    unfold atPin
    congr 1
    funext x;rw [readWord];exact propext (by tauto)
  unfold multiplier at w
  rw [Nat.sub_eq_zero_of_le stop,pow_zero] at w
  rw [eq,le_div_iff₀ (by positivity)]
  exact w.trans (mul_le_mul_of_nonneg_right (routeUpper b e lo hi h) (by positivity))
#print axioms projected
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
