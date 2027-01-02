import Uniform2754HighSourceSign
import Uniform2754HighSourceRoles
import Uniform2754HighSourceCanonical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
noncomputable section
set_option maxHeartbeats 3000000
section
section
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
variable (k : Fin 3) (x : Ticket) (i : ℕ) {n : ℕ}

def clean (a y : Ticket) := a=y ∨ ∃ (t : Fin 46) (j : ℕ) (z : ℤ),
  t.val=i+1+j ∧ j≤1 ∧ 0≤z ∧ z≤2 ∧
  (siblingFrame (Event.path k x) i).atSite j ((Event.path k a).site (i+1+j)) (1024+z) ∧
  known t (t.val/4) y a

theorem cleanSite {a y : Ticket} (m : clean k x i a y) (d : ℕ) (le : d ≤ i) :
    (Event.path k y).site (d+1)=(Event.path k a).site (d+1) := by
  rcases m with rfl|⟨t,j,z,l,_,_,_,_,q⟩
  · rfl
  exact knownSite k q _ (by omega)

theorem cleanSend {a y : Ticket} (m : clean k x i a y) (d : ℕ) (le : d ≤ i) :
    (Sibling (Event.path k y) d=Sibling (Event.path k x) d ∧ Event.digits x d≤Event.digits y d) ↔
    (Sibling (Event.path k a) d=Sibling (Event.path k x) d ∧ Event.digits x d≤Event.digits a d) := by
  rcases m with rfl|⟨_,_,_,t,u,v,w,p,q⟩
  · rfl
  exact signFree k x t u v w p q le

theorem cleanFirst (a b : Bucket n) (m : ∀ u, clean k x i (a u) (b u)) :
    First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i ↔
    First (Event.tapes k a) (Event.path k x) (Event.digits ∘ a) (Event.digits x) i := by
  have D (d : ℕ) (h : d ≤ i) :
      Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) d ↔
      Direct (Event.tapes k a) (Event.path k x) (Event.digits ∘ a) (Event.digits x) d := by
    apply or_congr
    · apply exists_congr
      intro u
      exact iff_of_eq (congrArg (fun s => s=Sibling (Event.path k x) d) (cleanSite k x i (m u) d h))
    exact exists_congr (fun u => cleanSend k x i (m u) d h)
  have I (d : ℕ) (h : d ≤ i) :
      Immediate (Event.tapes k b) (Event.path k x) d ↔
      Immediate (Event.tapes k a) (Event.path k x) d :=
    forall_congr' (fun c => exists_congr (fun u =>
      iff_of_eq (congrArg (fun s => Pair s (step (Sibling (Event.path k x) d) c))
        (cleanSite k x i (m u) d h))))
  exact and_congr Iff.rfl (and_congr (not_congr (D i le_rfl))
    (and_congr (not_congr (I i le_rfl)) (forall_congr' (fun d =>
      forall_congr' (fun l => or_congr (D d l.le) (I d l.le))))))
#print axioms cleanFirst
end

section
section
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
section
variable {n : ℕ} (l : Fin n)
abbrev PairDraw (n : ℕ) := Bucket n × Ticket
def place (e : Equiv.Perm (Ticket × Ticket)) (w : PairDraw n) : PairDraw n :=
  let u := e (w.1 l,w.2)
  (Function.update w.1 l u.1,u.2)

theorem undo (e : Equiv.Perm (Ticket × Ticket)) (w : PairDraw n) :
    place l e.symm (place l e w)=w := by
  rcases w with ⟨a,y⟩
  simp [place]

def transport (e : Equiv.Perm (Ticket × Ticket)) : Equiv.Perm (PairDraw n) :=
  ⟨place l e,place l e.symm,undo l e,undo l e.symm⟩

theorem bucketLift (A : Bucket n → Prop) :
    probability A = probability (fun z : PairDraw n => A z.1) := by
  unfold probability avg
  conv_rhs => rw [Fintype.sum_prod_type,Fintype.card_prod]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,Nat.cast_mul]
  have pos : (Fintype.card Ticket : ℚ) ≠ 0 := by positivity
  have pos' : (Fintype.card (Bucket n) : ℚ) ≠ 0 := by positivity
  field_simp

theorem placeCost (t : Fin 46) (cut : ℕ) (out : Bool) (A : Bucket n → Prop)
    (B : PairDraw n → Prop) (law : ∀ a y z, A a → bridge t cut out (a l) y z →
      B (Function.update a l y,z)) :
    probability A ≤ probability B := by
  let s := transport l (couple t cut out)
  have eq : probability B = probability (fun z => B (s z)) := by
    unfold probability avg
    rw [←Equiv.sum_comp s]
  rw [bucketLift,eq]
  exact probMono (fun z h => law z.1 _ _ h (swapLaw t cut out (z.1 l) z.2))
#print axioms placeCost
end

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
    (g : List Cover.Tile) (f : Fin g.length ↪ Fin n)
    (p : Fin g.length) (t : Fin 46) (cut : ℕ) (out : Bool)

def beforeSuffix (b : Bucket n) :=
  First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i ∧
    ∀ l, occupied k x i (g.get l) (b (f l))

def shadow (z : PairDraw n) :=
  beforeSuffix k x i g f z.1 ∧
  ∃ a, bridge t cut out a (z.1 (f p)) z.2 ∧
    suffix k n x i (Function.update z.1 (f p) a)

theorem preserveFront (tr : g ∈ Cover.triples)
    (ts : t.val=i+1+(g.get p).1) (cc : t.val/4≤cut)
    (b : Bucket n) (y : Ticket) (u : beforeSuffix k x i g f b)
    (q : known t cut y (b (f p))) :
    beforeSuffix k x i g f (Function.update b (f p) y) := by
  have bound : ∀ r ∈ Cover.triples, ∀ z ∈ r, z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2 := by decide
  obtain ⟨a,l,r⟩ := bound g tr _ (List.get_mem g p)
  have e (j) : clean k x i (b j) (Function.update b (f p) y j) := by
    by_cases h : j=f p
    · subst j
      rw [Function.update_self]
      exact Or.inr ⟨t,(g.get p).1,(g.get p).2,ts,a,l,r,u.2 p,q.1,q.2.1,
        fun j w => q.2.2 j (w.trans_le cc)⟩
    exact Or.inl (Function.update_of_ne h _ _).symm
  refine ⟨(cleanFirst k x i _ _ e).mpr u.1,?_⟩
  intro j
  by_cases h : j=p
  · subst j
    rw [Function.update_self,occupied,knownSite k q _ ts.ge]
    exact u.2 p
  rw [Function.update_of_ne (fun r => h (f.injective r))]
  exact u.2 j

theorem shadowPrice (tr : g ∈ Cover.triples)
    (ts : t.val=i+1+(g.get p).1) (cc : t.val/4≤cut) :
    probability (fixedRole k x i g f) ≤ probability (shadow k x i g f p t cut out) := by
  apply placeCost (f p) t cut out
  intro b y z h q
  refine ⟨preserveFront k x i g f p t cut tr ts cc b y ⟨h.1.1,h.2⟩ q.1,b (f p),?_,?_⟩
  · simpa only [Function.update_self] using q
  simpa using h.1.2
#print axioms shadowPrice
end

section
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
section
variable (k : Fin 3) (x y : Ticket)
theorem sentDifferent (t : ℕ) (sent : Sibling (Event.path k y) t=Sibling (Event.path k x) t)
    (apart : (Event.path k y).site t≠(Event.path k x).site t) :
    (Event.path k y).site (t+1) ≠ (Event.path k x).site (t+1) := by
  intro e
  rw [Path.follows,Path.follows] at e
  have g : Pair ((Event.path k y).site t)
      (step ((Event.path k x).site t) ((Event.path k x).dir t)) := by
    rw [←e]
    exact pairStep _ _
  apply apart
  apply pairParent g
  unfold Sibling at sent
  rw [←sent]
  exact pairStep _ _

theorem afterSend (t d : ℕ) (lt : t<d) (word : t/4=d/4)
    (sent : Sibling (Event.path k y) t=Sibling (Event.path k x) t)
    (apart : (Event.path k y).site t≠(Event.path k x).site t) :
    Sibling (Event.path k y) d≠Sibling (Event.path k x) d := by
  intro e
  obtain ⟨v,l,u,q⟩ := sendGap k x y t sent
  have nz : v≠0 := by
    intro a
    apply sentDifferent k x y t sent apart
    apply Fin.ext
    unfold Geometry.same at q
    omega
  let n := d-(t+1)
  have g := physicalGap (Event.tapes k (fun _ : Unit => y)) (Event.path k x) (t+1) n () q
  rw [show t+1+n=d by unfold n;omega] at g
  obtain ⟨w,z⟩ := noInsideWord g l u (show n≤3 by unfold n;omega) nz
  simp only [Event.tapes] at w z
  have ne : ¬Geometry.same ((Event.path k y).site d).val ((Event.path k x).site d).val := by
    intro r
    apply w
    unfold Geometry.same at *
    omega
  rcases aliasOnly (bitNat _) (bitNat _) ne (eqChild _ _ _ _ e) with a|a
  · apply z
    refine ⟨0,by decide,by decide,?_⟩
    unfold Geometry.same at a ⊢
    omega
  apply z
  refine ⟨1,by decide,by decide,?_⟩
  unfold Geometry.same at a ⊢
  omega
#print axioms afterSend
end

section
variable (k : Fin 3) (x : Ticket) (t : Fin 46) (out : Bool) (u : Site)

def pivot :=
  if step u (!out)=Sibling (Event.path k x) t.val then t.val/4+1 else t.val/4

def active (a y z : Ticket) := if Event.turn a t.val=out then z else y

variable {a y z : Ticket}
theorem switchKnown (e : bridge t (pivot k x t out u) out a y z) :
    known t (t.val/4) y a := by
  refine ⟨e.1.1,e.1.2.1,fun j h => e.1.2.2 j ?_⟩
  unfold pivot
  split <;> omega

theorem switchFuture (e : bridge t (pivot k x t out u) out a y z) :
    holds t (pivot k x t out u) (active t out a y z) a := by
  have w := e.2.2
  unfold active
  split <;> split at w <;> first | assumption | contradiction

theorem activeDigit (atSite : (Event.path k a).site t.val=u) (apart : u≠(Event.path k x).site t.val)
    (e : bridge t (pivot k x t out u) out a y z) (d : ℕ) (later : t.val<d)
    (send : Sibling (Event.path k a) d=Sibling (Event.path k x) d) :
    Event.digits (active t out a y z) d=Event.digits a d := by
  by_cases past : pivot k x t out u ≤ d/4
  · exact copyDigit t _ (switchFuture k x t out u e) d past
  have same : t.val/4=d/4 := by unfold pivot at past;split at past <;> omega
  unfold active
  split
  next h =>
    have m : Sibling (Event.path k a) t.val=Sibling (Event.path k x) t.val := by
      unfold pivot at past
      split at past
      next q =>
        change step _ (!(Event.turn a t.val))=_
        rw [atSite,h,q]
      omega
    exact (afterSend k x a t.val d later same m (atSite ▸ apart) send).elim
  next => exact keepDigit t _ out e d (by omega)

theorem onEdge (atSite : (Event.path k a).site t.val=u)
    (e : bridge t (pivot k x t out u) out a y z) (h : Event.turn a t.val=out)
    (send : Sibling (Event.path k a) t.val=Sibling (Event.path k x) t.val) :
    Event.digits y t.val=Event.digits a t.val := by
  apply keepDigit t _ out e
  change step _ (!(Event.turn a t.val))=_ at send
  rw [atSite,h] at send
  simp [pivot,send]
#print axioms activeDigit
#print axioms onEdge
end

variable (t : Fin 46) (cut : ℕ) (out : Bool)
def resume (y z : Ticket) := if (!(Event.turn y t.val))=out then z else y

def replay (y z : Ticket) :=
  deal.symm (append t cut (complement t (deal y)) (deal (resume t out y z)))

theorem restored {a y z : Ticket} (e : bridge t cut out a y z) : replay t cut out y z=a := by
  have future' : holds t cut (resume t out y z) a := by
    unfold resume
    rw [e.2.1,Bool.not_not]
    have p := e.2.2
    split <;> split at p <;> first | assumption | contradiction
  apply deal.injective
  rw [replay,Equiv.apply_symm_apply]
  refine Prod.ext e.1.1 (Prod.ext ?_ (Prod.ext ?_ future'.2.2))
  · funext j
    rcases lt_trichotomy j t with h|h|h
    · simp only [append,complement,if_neg (not_lt_of_ge h.le),if_neg h.ne]
      exact e.1.2.1 j h
    · subst j
      simp only [append,complement,lt_self_iff_false,if_false,if_true]
      change (!(Event.turn y t.val))=Event.turn a t.val
      rw [e.2.1,Bool.not_not]
    · simp only [append,if_pos h]
      exact future'.1 j h
  funext j
  by_cases h : cut≤j.val
  · simp only [append,if_pos h]
    exact future'.2.1 j h
  simp only [append,complement,if_neg h]
  exact e.1.2.2 j (by omega)

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
    (g : List Cover.Tile) (f : Fin g.length ↪ Fin n) (p : Fin g.length)
def resumedSuffix (w : PairDraw n) :=
  beforeSuffix k x i g f w.1 ∧
    suffix k n x i (Function.update w.1 (f p) (replay t cut out (w.1 (f p)) w.2))

theorem resumePrice (tr : g ∈ Cover.triples) (ts : t.val=i+1+(g.get p).1)
    (cc : t.val/4≤cut) :
    probability (fixedRole k x i g f) ≤ probability (resumedSuffix t cut out k x i g f p) := by
  refine (shadowPrice k x i g f p t cut out tr ts cc).trans ?_
  apply probMono
  rintro w ⟨u,a,e,h⟩
  refine ⟨u,?_⟩
  rw [restored t cut out e]
  exact h
#print axioms resumePrice
end

section
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
variable (t : Fin 46) (cut : ℕ) (out : Bool)
theorem replayBridge (y z : Ticket) : bridge t cut out (replay t cut out y z) y z := by
  obtain ⟨⟨a,b⟩,e⟩ := (couple t cut out).surjective (y,z)
  have q := swapLaw t cut out a b
  rw [e] at q
  exact (restored t cut out q).symm ▸ q

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
    (g : List Cover.Tile) (f : Fin g.length ↪ Fin n) (p : Fin g.length)

theorem swapEqual (tr : g ∈ Cover.triples) (ts : t.val=i+1+(g.get p).1)
    (cc : t.val/4≤cut) :
    probability (fixedRole k x i g f) = probability (resumedSuffix t cut out k x i g f p) := by
  refine le_antisymm (resumePrice t cut out k x i g f p tr ts cc) ?_
  let T := transport (f p) (couple t cut out)
  have eq : probability (resumedSuffix t cut out k x i g f p) =
      probability (fun z => resumedSuffix t cut out k x i g f p (T z)) := by
    unfold probability avg
    rw [←Equiv.sum_comp T]
  rw [eq,bucketLift]
  apply probMono
  rintro ⟨b,c⟩ ⟨h,w⟩
  let y := (couple t cut out (b (f p),c)).1
  let z := (couple t cut out (b (f p),c)).2
  let B := Function.update b (f p) y
  have m : bridge t cut out (b (f p)) (B (f p)) z := by
    simpa only [B,Function.update_self] using swapLaw t cut out (b (f p)) c
  have inv : known t cut (b (f p)) (B (f p)) :=
    ⟨m.1.1.symm,fun j l => (m.1.2.1 j l).symm,fun j l => (m.1.2.2 j l).symm⟩
  have a := preserveFront k x i g f p t cut tr ts cc B (b (f p)) h inv
  change suffix k n x i (Function.update B (f p) (replay t cut out (B (f p)) z)) at w
  rw [restored t cut out m] at w
  have original : Function.update B (f p) (b (f p))=b := by simp [B]
  rw [original] at w a
  exact ⟨⟨a.1,w⟩,a.2⟩
#print axioms swapEqual
end

open Contacts Batch Paths Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3) (x : Ticket) (i : ℕ) (g : List Cover.Tile)

def rightIndex (tr : g ∈ Cover.triples) : Fin g.length :=
  ⟨2,(by decide : ∀ r ∈ Cover.triples, 2<r.length) g tr⟩

theorem rightTile (tr : g ∈ Cover.triples) :
    (g.get (rightIndex g tr)).1≤1 ∧
    (g.get (rightIndex g tr)).2=size (g.get (rightIndex g tr)).1 := by
  simp [Cover.triples] at tr
  rcases tr with rfl|rfl|rfl <;> simp [rightIndex,size]

def placeTime (hi : i<44) (tr : g ∈ Cover.triples) : Fin 46 :=
  ⟨i+1+(g.get (rightIndex g tr)).1,by have e := (rightTile g tr).1;omega⟩

def rightSite (f : FrameOf) (j : ℕ) : Site :=
  if h : ∃ s, f.atSite j s (1024+size j) then h.choose else f.site

theorem rightSiteEq (f : FrameOf) (j : ℕ) (a : Site) (e : f.atSite j a (1024+size j)) :
    rightSite f j=a := by
  have h : ∃ s, f.atSite j s (1024+size j) := ⟨a,e⟩
  rw [rightSite,dif_pos h]
  exact samePoint h.choose_spec e

def edgeCut (hi : i<44) (tr : g ∈ Cover.triples) :=
  let r := firstFrame k x i
  pivot k x (placeTime i g hi tr) (r.turnBit false)
    (rightSite r (g.get (rightIndex g tr)).1)

def swappedQuote (hi : i<44) (n : ℕ) :=
  if tr : g ∈ Cover.triples then
    if fit : g.length≤n then
      (n.descFactorial g.length : ℚ) * probability
        (resumedSuffix (placeTime i g hi tr) (edgeCut k x i g hi tr)
          ((firstFrame k x i).turnBit false) k x i g (Fin.castLEEmb fit) (rightIndex g tr))
    else 0
  else 0

theorem fixedSwap (hi : i<44) (n : ℕ) (tr : g ∈ Cover.triples) :
    roleQuote k x i n hi g = swappedQuote k x i g hi n := by
  rw [swappedQuote,dif_pos tr,roleQuote]
  split
  next fit =>
    rw [←(roleRule k x i g hi (Fin.castLEEmb fit)).pass.total]
    apply congrArg ((n.descFactorial g.length:ℚ)* ·)
    apply swapEqual _ _ _ _ _ _ _ _ _ tr rfl
    unfold edgeCut pivot
    dsimp
    split <;> omega
  next => rfl

theorem swappedThree {n : ℕ} (hi : i<44) {h : ℕ} (hh : h≤11) (lo : 2≤h) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ r ∈ Cover.triples.toFinset, swappedQuote k y i r hi n) := by
  refine (canonicalThree k i hi hh lo).trans_eq ?_
  apply congrArg (fun f => Load.unitCap k * avg f)
  funext y
  exact sum_congr rfl (fun r m => fixedSwap k y i r hi n (List.mem_toFinset.mp m))
#print axioms swappedThree
end

open Contacts Batch Paths Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3) (x : Ticket) (i : ℕ)

theorem startOne :
    (firstFrame k x i).atSite 0 ((Event.path k x).site (i+1)) 1 := by
  rw [Path.follows]
  unfold firstFrame FrameOf.atSite orient Sibling Geometry.same
  cases a : (Event.path k x).dir i <;> simp [step,size] <;> omega

def virtual : ℕ → Site
  | 0 => (Event.path k x).site (i+1)
  | j+1 => step (virtual j) ((firstFrame k x i).turnBit false)

theorem virtualSite (j : ℕ) :
    (firstFrame k x i).atSite j (virtual k x i j) (size j) := by
  induction j with
  | zero => exact startOne k x i
  | succ j ih =>
    rw [virtual,size_succ]
    simpa only [Bool.toNat_false,Nat.cast_zero,add_zero] using
      (firstFrame k x i).stepSite ih false

theorem targetBand (j : ℕ) :
    ∃ z, size j ≤ z ∧ z < 2*size j ∧
    (firstFrame k x i).atSite j ((Event.path k x).site (i+1+j)) z := by
  induction j with
  | zero => exact ⟨1,by decide,by decide,startOne k x i⟩
  | succ j ih =>
    obtain ⟨z,l,r,e⟩ := ih
    let f := firstFrame k x i
    let d := (Event.path k x).dir (i+1+j)
    let c := f.turnBit d
    have a : f.turnBit c=d := by
      unfold c FrameOf.turnBit
      cases f.reverse <;> simp
    have b := bitNat c
    unfold Geometry.bit at b
    rw [size_succ,←Nat.add_assoc,Path.follows]
    refine ⟨2*z+c.toNat,by omega,by omega,?_⟩
    have g := f.stepSite e c
    rw [a] at g
    exact g

theorem apartSite (j : ℕ) (hj : j≤9) {u : Site}
    (hit : (firstFrame k x i).atSite j u (1024+size j)) :
    u≠(Event.path k x).site (i+1+j) := by
  intro e
  obtain ⟨z,l,r,p⟩ := targetBand k x i j
  rw [←e] at p
  have h : size j ≤ 512 := size_mono hj
  have g := size_pos j
  unfold FrameOf.atSite Geometry.same at p hit
  omega

theorem sharedSite (j : ℕ) {u : Site}
    (hit : (firstFrame k x i).atSite j u (1024+size j)) :
    step u ((firstFrame k x i).turnBit true) = virtual k x i (j+1) :=
  meetEdge hit (virtualSite k x i j)
#print axioms apartSite
#print axioms sharedSite
end

open Contacts Batch Paths Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
section
variable {k : Fin 3} {x : Ticket} {i j : ℕ} {u : Site} {t : Fin 46} {a y z : Ticket}
def walk (p : Site) (w : Ticket) (start : ℕ) : ℕ → Site
  | 0 => p
  | h+1 => step (walk p w start h) (Event.turn w (start+h))

theorem followTail {cut : ℕ} {r : Ticket} (h : holds t cut r a) (d : ℕ)
    (le : t.val+1+d ≤ 46) :
    (Event.path k a).site (t.val+1+d) =
      walk ((Event.path k a).site (t.val+1)) r (t.val+1) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc,Path.follows,walk,ih (by omega)]
    exact congrArg _ (show Event.turn a (t.val+1+d)=Event.turn r (t.val+1+d) from
      (h.1 ⟨_,by omega⟩ (by change t.val < t.val+1+d;omega)).symm)

def nextSite (k : Fin 3) (x : Ticket) (i j : ℕ) (u : Site) (t : Fin 46) (y : Ticket) :=
  let out := (firstFrame k x i).turnBit false
  if (!(Event.turn y t.val))=out then step u out
  else step (virtual k x i j) (Event.turn y t.val)

theorem ownerPath {cut : ℕ} (atSite : (Event.path k a).site t.val=u)
    (hit : (firstFrame k x i).atSite j u (1024+size j))
    (e : bridge t cut ((firstFrame k x i).turnBit false) a y z)
    (d : ℕ) (le : t.val+1+d≤46) :
    (Event.path k a).site (t.val+1+d) =
      walk (nextSite k x i j u t y) (resume t ((firstFrame k x i).turnBit false) y z)
        (t.val+1) d := by
  unfold nextSite resume
  rw [e.2.1,Bool.not_not]
  dsimp only
  split
  next h =>
    have r := e.2.2
    rw [if_pos h] at r
    rw [followTail r d le,Path.follows,atSite]
    change walk (step u (Event.turn a t.val)) _ _ _ = _
    rw [h]
  next h =>
    obtain ⟨q,w⟩ := seamVisit hit (virtualSite k x i j) e h
    rw [e.2.1] at q
    rw [followTail w d le,Path.follows,atSite]
    change walk (step u (Event.turn a t.val)) _ _ _ = _
    rw [q]
#print axioms ownerPath
end

variable {k : Fin 3} {x : Ticket} {i j : ℕ} {u : Site} {t : Fin 46} {a y z : Ticket}
variable {out : Bool} {cut : ℕ}
theorem resumed (e : bridge t cut out a y z) :
    holds t cut (resume t out y z) a := by
  unfold resume
  rw [e.2.1,Bool.not_not]
  have v := e.2.2
  split <;> split at v <;> first | assumption | contradiction

theorem futureBit (e : bridge t cut out a y z) {d : ℕ} (lt : t.val<d) (last : d<46) :
    Event.turn (resume t out y z) d=Event.turn a d :=
  (resumed e).1 ⟨d,last⟩ lt

theorem laterRank (ts : t.val=i+1+j) (hj : j≤9)
    (atSite : (Event.path k a).site t.val=u)
    (hit : (firstFrame k x i).atSite j u (1024+size j))
    (e : bridge t (pivot k x t out u) out a y z)
    {d : ℕ} (lt : t.val<d)
    (sent : Sibling (Event.path k a) d=Sibling (Event.path k x) d) :
    Event.digits (resume t out y z) d=Event.digits a d := by
  have apart : u≠(Event.path k x).site t.val := ts.symm ▸ apartSite k x i j hj hit
  rw [resume,e.2.1,Bool.not_not]
  exact activeDigit k x t out u atSite apart e d lt sent

def transferredEnd (k : Fin 3) (x : Ticket) (i j : ℕ) (u : Site) (t : Fin 46)
    (y z : Ticket) : Contacts.End :=
  let r := resume t ((firstFrame k x i).turnBit false) y z
  ⟨walk (nextSite k x i j u t y) r (t.val+1) (44-(t.val+1)),
    Event.turn r 44,Event.turn r 45,Event.last r⟩

theorem guardEnd (early : t.val<44)
    (atSite : (Event.path k a).site t.val=u)
    (hit : (firstFrame k x i).atSite j u (1024+size j))
    (e : bridge t cut ((firstFrame k x i).turnBit false) a y z) :
    transferredEnd k x i j u t y z=Event.terminal k a := by
  have p := ownerPath atSite hit e (44-(t.val+1)) (by omega)
  rw [show t.val+1+(44-(t.val+1))=44 by omega] at p
  let r := resume t ((firstFrame k x i).turnBit false) y z
  have m : (splitRanks r.2).2=(splitRanks a.2).2 := (resumed e).2.2
  have l : Event.last r=Event.last a := by unfold Event.last;rw [m]
  change Contacts.End.mk _ (Event.turn r 44) (Event.turn r 45) (Event.last r)=_
  rw [←p,futureBit e early (by decide),futureBit e (by omega : t.val<45) (by decide),l]
  rfl
#print axioms laterRank
#print axioms guardEnd
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
