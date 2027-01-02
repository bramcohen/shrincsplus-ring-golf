import Uniform2754HighSourceOrbitFirstFactor
import Uniform2754HighSourceOrbitFirstAverage
import Uniform2754HighSourceOrbitFirstForced
import Uniform2754HighSourceOrbitFirstLatest
import Uniform2754HighSourceOrbitFirstFamily
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
section
section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
theorem cancelSlope (i : ℕ) (x y : ℤ)
    (e : Geometry.same (size i*x) (size i*y)) : Geometry.same x y := by
  induction i with
  | zero => simpa [size] using e
  | succ i ih =>
    rw [size_succ,mul_assoc,mul_assoc] at e
    exact ih (same_of_double e)

def landing (r : Bool) (i : ℕ) (z : ℤ) (s : Site) : Site :=
  ⟨((size i*s.val + if r then size i-1-z else z)%2049).toNat,by omega⟩

theorem lands (r : Bool) (i : ℕ) (z : ℤ) (s x : Site) :
    (FrameOf.mk s r).atSite i x z ↔ x=landing r i z s := by
  rw [Fin.ext_iff]
  cases r <;> simp only [FrameOf.atSite,Geometry.same,Geometry.orient,landing,
    Bool.false_eq_true,if_false,if_true] <;> omega

theorem oneLanding (r : Bool) (i : ℕ) (z : ℤ) : Function.Injective (landing r i z) := by
  intro s t e
  have a := (lands r i z s _).mpr e.symm
  have b := (lands r i z t _).mpr rfl
  have h : Geometry.same (size i*s.val) (size i*t.val) := by
    cases r <;> simp only [FrameOf.atSite,Geometry.same,Geometry.orient,
      Bool.false_eq_true,if_false,if_true] at a b ⊢ <;> omega
  have q := cancelSlope i _ _ h
  unfold Geometry.same at q
  apply Fin.ext
  omega

#print axioms oneLanding
end Suffix
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix

def turns (x : Ticket) (c : ℕ) : List Bool → Prop
  | [] => True
  | b::bs => Event.turn x c=b ∧ turns x (c+1) bs

theorem readWord (k : Fin 3) (H : Ticket → Prop) (x : Ticket) (s : Site) (c : ℕ)
    (bs : List Bool) : word k H c s bs x ↔
      H x ∧ (Event.path k x).site c=s ∧ turns x c bs := by
  induction bs generalizing H c s with
  | nil => simp [word,turns]
  | cons b bs ih =>
    rw [word,ih,turns]
    refine ⟨fun e => ⟨e.1.1,e.1.2.1,e.1.2.2,e.2.2⟩,?_⟩
    rintro ⟨h,v,u,w⟩
    refine ⟨⟨h,v,u⟩,?_,w⟩
    rw [(Event.path k x).follows,v]
    exact congrArg (step s) u

structure Role where
  lag : ℕ
  offset : ℤ
  bits : List Bool

def visit (k : Fin 3) (B : ℕ) (face : FrameOf) (v : Role) (x : Ticket) : Prop :=
  face.atSite v.lag ((Event.path k x).site (B+v.lag)) v.offset ∧ turns x (B+v.lag) v.bits

theorem readVisit (k : Fin 3) (H : Ticket → Prop) (B : ℕ) (v : Role)
    (r : Bool) (y : Site) (x : Ticket) :
    word k H (B+v.lag) (landing r v.lag v.offset y) v.bits x ↔
      H x ∧ visit k B ⟨y,r⟩ v x := by
  rw [readWord,visit,lands]
#print axioms readVisit
end Suffix
end

section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
variable {k : Fin 3} {H : Family n} {a : Fin n} {z : Spot}
theorem exposedRate {u : ℕ} (vis : Exposed k u (H a)) (lo : u ≤ t+z.1) (hi : t+z.1 ≤ 46) :
    rateTest f k t g H a z (1 / (2:ℚ)^(min 11 (t+z.1-u))) := by
  by_cases hit : ∃ x,H a x ∧ matched f k t g z x
  · obtain ⟨x,_,v⟩ := hit
    refine le_trans ?_ (pointAfter vis lo hi ((Event.path k x).site (t+z.1)))
    apply probMono
    intro y h
    exact ⟨h.1,FrameOf.siteUnique (show f.atSite z.1 _ _ from h.2.2.2) v.2.2⟩
  unfold rateTest
  have none := not_exists.mp hit
  have zero : probability (fun x => H a x ∧ matched f k t g z x) = 0 := by
    simp [probability,avg,Masks.ind,none]
  rw [zero]
  exact mul_nonneg (probNN _) (by positivity)

theorem freshRate (vis : Exposed k t (H a)) (hi : t+11+z.1 ≤ 46) :
    rateTest f k (t+11) g H a z (1 / 2048) := by
  have u := exposedRate (f:=f) (t:=t+11) (z:=z) (g:=g) vis (by omega) hi
  rw [min_eq_left (by omega)] at u
  norm_num at u
  exact u

def canFollow (y x : ℤ) (j : ℕ) (z : Spot) :=
  Geometry.reaches (1024+x) (11+z.1-j) (size z.1*y+(1024+z.2))

def following (y x : ℤ) (j : ℕ) (z : Spot) : ℚ :=
  if canFollow y x j z then 1 / (2:ℚ)^(min 11 (11+z.1-j)) else 0

theorem followNN (y x : ℤ) (j : ℕ) (z : Spot) : 0 ≤ following y x j z := by
  unfold following
  split <;> positivity

theorem geometry {v : FrameOf} {x y : ℤ} {j : ℕ} {r : Ticket}
    (rev : f.reverse=v.reverse) (site : f.atSite 11 v.site y) (hj : j < 11)
    (first : f.atSite j ((Event.path k r).site (t+j)) (1024+x))
    (last : matched v k (t+11) g z r) : canFollow y x j z := by
  let w := Event.path k r
  have u := FrameOf.reachFrom first
    (orientReach f.reverse f.site.val j (tapeReach w.site w.dir w.follows (t+j) (11+z.1-j)))
  rw [show t+j+(11+z.1-j)=t+11+z.1 by omega,
      show j+(11+z.1-j)=11+z.1 by omega] at u
  obtain ⟨b,lo,hi,c⟩ := u
  have endSite := combineFrames rev site
    (show v.atSite z.1 (w.site (t+11+z.1)) (1024+z.2) from last.2.2)
  exact ⟨b,lo,hi,Eq.trans c endSite⟩

theorem oldRate {v : FrameOf} {x y : ℤ} {j : ℕ} (rev : f.reverse=v.reverse)
    (site : f.atSite 11 v.site y) (hj : j < 11) (hi : t+11+z.1 ≤ 46)
    (vis : Exposed k (t+j) (H a))
    (first : ∀ r,H a r → f.atSite j ((Event.path k r).site (t+j)) (1024+x)) :
    rateTest v k (t+11) g H a z (following y x j z) := by
  unfold following
  split
  · have u := exposedRate (f:=v) (t:=t+11) (z:=z) (g:=g) vis (by omega) hi
    rw [show t+11+z.1-(t+j)=11+z.1-j by omega] at u
    exact u
  rename_i impossible
  have none (r : Ticket) : ¬ (H a r ∧ matched v k (t+11) g z r) :=
    fun m => impossible (geometry rev site hj (first r m.1) m.2)
  unfold rateTest
  rw [mul_zero]
  have zero : probability (fun x => H a x ∧ matched v k (t+11) g z x) = 0 := by
    simp [probability,avg,Masks.ind,none]
  exact zero.le
#print axioms freshRate
#print axioms oldRate
end

section
section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
variable {j : ℕ} {i : Fin 63} {k : Fin 3} {r : Ticket} {y : ℤ}
    {xs : Demand n}

def reused (xs : Demand n) (y : ℤ) (a : Fin n) :=
  following y (latest xs a).x (latest xs a).i

theorem validCenter (s : xs∈choices n j i k r y) (w : WindowPlan j i) :
    let f := firstFrame k r j
    let v := adjusted j i k r y w
    f.reverse=v.reverse ∧ f.atSite 11 v.site (y+w.offset) := by
  obtain ⟨b,h,rfl⟩ := mem_image.mp s
  obtain ⟨_,_,_,_,m⟩ := (mem_filter.mp h).2.2
  obtain ⟨v,rev,site,_⟩ := m w.offset w.width w.left w.inside w.right
  dsimp only [adjusted]
  rw [sameFrame rev site]
  exact ⟨rev.symm,site⟩

theorem tested (s : xs∈choices n j i k r y) (l : j < 26) (w : WindowPlan j i)
    {H : Family n} (vis : ∀ a, Exposed k (j+1) (H a))
    (a : Fin n) (ha : a∈names xs) (z : Spot) (hz : z∈slotsHere w.width w.depth) :
    rateTest (adjusted j i k r y w) k (j+12) w.width (markedHistory H xs k r j)
      a z (reused xs (y+w.offset) a z) := by
  obtain ⟨rev,site⟩ := validCenter s w
  have h := latestSpec xs ha
  have b := (slotsMem _).mp hz
  have c := w.time
  refine oldRate rev site (earlyMark s h.1) (by omega) (releaseMark s l vis a) ?_
  exact fun x hx => hx.2 _ h.1 h.2.1

def unused (xs : Demand n) := univ \ (names xs).toFinset

theorem plainGate (s : xs∈choices n j i k r y) (l : j < 26) (w : WindowPlan j i)
    {H : Family n} (vis : ∀ a, Exposed k (j+1) (H a))
    {P : Bucket n → Prop}
    (asks : ∀ b,P b → history H b ∧ shape k (Event.path k r) j xs b)
    {o A : ℚ} (ho : 0 ≤ o) (ha : 0 ≤ A)
    (price : ∀ m ≤ (slotsHere w.width w.depth).card,
       orderedCost (unused xs) (fun _ => 1/2048) m ≤ A*o^m)
    (S : Finset Spot) (sub : S ⊆ slotsHere w.width w.depth) :
    gate (adjusted j i k r y w) k (j+12) w.width o (reused xs (y+w.offset)) (names xs) P univ S
      (probability (history (markedHistory H xs k r j))*A) := by
  have nd : (names xs).Nodup := by simp [names,List.nodup_dedup]
  refine gateFromHistory k ho ha (fun _ _ => followNN _ _ _ _) _ _ _ price _ nd univ rfl
    (markedHistory H xs k r j) P ?_ S sub (tested s l w vis) ?_ le_rfl
  · intro b h a
    obtain ⟨u,q⟩ := asks b h
    refine ⟨u a,?_⟩
    intro z hz eq
    subst a
    exact q z hz
  intro a u z hz
  have m : a∉names xs := fun h => (mem_sdiff.mp u).2 (List.mem_toFinset.mpr h)
  have b := (slotsMem _).mp hz
  have c := w.time
  exact freshRate (releaseFresh vis m) (by omega)
#print axioms plainGate
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
def held (k : Fin 3) (f : FrameOf) (t : ℕ) (g : ℤ) (H : Family n)
    (D : Fin n → Option Spot) : Family n :=
  fun a x => H a x ∧ ∀ z, D a=some z → matched f k t g z x

def stamp (D : Fin n → Option Spot) (a : Fin n) : ℕ :=
  match D a with
  | some z => z.1
  | none => 0

theorem freeze {k : Fin 3} {H : Family n}
    (D : Fin n → Option Spot) (vis : ∀ a, Exposed k t (H a))
    (time : ∀ a, t+stamp D a≤46) (a : Fin n) :
    Exposed k (t+stamp D a) (held k f t g H D a) := by
  refine ((vis a).later (Nat.le_add_right _ _)).both ?_
  intro v hv m x b e z ez
  have q : stamp D a=z.1 := by simp [stamp,ez]
  rw [q] at hv
  have lim := time a
  rw [q] at lim
  unfold matched touched
  rw [Wide.start k x v b hv lim]
  exact e z ez

theorem freezePrimary {j : ℕ} {i : Fin 63} {k : Fin 3} {r : Ticket} {y : ℤ} {xs : Demand n}
    (s : xs∈choices n j i k r y) (l : j < 26)
    {H : Family n} (vis : ∀ a, Exposed k (j+1) (H a)) (a : Fin n) :
    Exposed k (j+12) (markedHistory H xs k r j a) := by
  by_cases m : a∈names xs
  · have z := earlyMark s (latestSpec xs m).1
    exact (releaseMark s l vis a).later (by omega)
  exact (releaseFresh vis m).later (by omega)

#print axioms freeze
#print axioms freezePrimary
end Suffix
end

section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open Return

theorem cutSum (k : Fin 3) (Q : Ticket → Prop) (B : ℕ) (A : Site → ℚ) :
    avg (fun x => Masks.ind (Q x)*A ((Event.path k x).site B)) =
    ∑ y, atPin k Q B y*A y := by
  unfold atPin probability
  simp_rw [mul_comm (avg _) (A _),←Return.avgMultiple,←Return.avgSeries]
  congr 1
  funext x
  by_cases h : Q x <;> simp [Masks.ind,h]

theorem cutWord (k : Fin 3) {Q : Ticket → Prop} (B : ℕ) (bs : List Bool)
    (t : ℕ) (v : Exposed k t Q) (h : t+11 ≤ B) (endTime : B+bs.length≤46)
    (A : Site → ℚ) (nn : ∀ y,0≤A y) :
    avg (fun x => Masks.ind (Q x ∧ turns x B bs)*A ((Event.path k x).site B)) ≤
      probability Q / 2^bs.length * ((∑ y,A y)/2048) := by
  rw [cutSum,←mul_div_assoc,←div_mul_eq_mul_div,mul_sum]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (nn y)
  have z := eachWord (c:=B) v y bs endTime
  have eq : atPin k (fun x => Q x ∧ turns x B bs) B y = probability (word k Q B y bs) := by
    unfold atPin
    congr 1
    funext x
    rw [readWord]
    exact propext (by tauto)
  rw [eq]
  rw [show multiplier t B=1/2048 by
    unfold multiplier
    rw [show t-B=0 by omega,show min 11 (B-t)=11 by omega]
    norm_num] at z
  rw [div_right_comm,le_div_iff₀ (by positivity)]
  simpa only [mul_one_div] using z
#print axioms cutWord
end Suffix
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
def joint (k : Fin 3) (B : ℕ) (r : Bool) (A : Family n)
    (S : Finset (Fin n)) (v : Fin n → Role) (y : Site) (b : Bucket n) :=
  history A b ∧ ∀ i∈S, visit k B ⟨y,r⟩ (v i) (b i)

theorem jointEq (k : Fin 3) (B : ℕ) (r : Bool) (A : Family n)
    (S : Finset (Fin n)) (v : Fin n → Role) (y : Site) :
    joint k B r A S v y = history (chooseWord k A S
      (fun i => B+(v i).lag) (fun i => landing r (v i).lag (v i).offset)
      (fun i => (v i).bits) y) := by
  funext b
  apply propext
  have eq (i : Fin n) : chooseWord k A S
      (fun i => B+(v i).lag) (fun i => landing r (v i).lag (v i).offset)
      (fun i => (v i).bits) y i (b i) ↔
      A i (b i) ∧ (i∈S → visit k B ⟨y,r⟩ (v i) (b i)) := by
    by_cases hi : i∈S
    · simp only [chooseWord,if_true,readVisit,hi,true_implies]
    simp [chooseWord,hi]
  simp only [joint,history,eq,forall_and]

theorem jointPrice {k : Fin 3} {B : ℕ} (r : Bool) {A : Family n}
    {S : Finset (Fin n)} (v : Fin n → Role) {a : Fin n} (ha : a∈S) (j : Fin n → ℕ)
    (vis : ∀ i∈S,Exposed k (t+j i) (A i)) (hj : j a≤11) (cut : t≤B)
    (endTime : ∀ i∈S,B+(v i).lag+(v i).bits.length≤46) :
    (∑ y, probability (joint k B r A S v y))/2048 ≤
      probability (history A) * (∏ i∈S,fee t (B+(v i).lag) (v i).bits) *
      ∏ i∈S.erase a,excess t (B+(v i).lag) (j i) := by
  simp_rw [jointEq]
  rw [div_le_iff₀ (by norm_num : (0:ℚ)<2048)]
  refine le_trans (tradeWords k A S ha t (fun i => B+(v i).lag) j
    (fun i => landing r (v i).lag (v i).offset) (fun i => (v i).bits)
    vis (oneLanding _ _ _) hj (fun _ _ => by omega) endTime) ?_
  exact le_of_eq (by ring)

theorem physicalVisits {k : Fin 3} {B : ℕ} (r : Bool) {A : Family n}
    {S : Finset (Fin n)} (v : Fin n → Role) {a : Fin n} (ha : a∈S)
    (D : Fin n → Option Spot) (vis : ∀ i,Exposed k t (A i))
    (time : ∀ i,t+stamp D i≤46) (hj : stamp D a≤11) (cut : t≤B)
    (endTime : ∀ i∈S,B+(v i).lag+(v i).bits.length≤46)
    {Q : Ticket → Prop} {w : ℕ} (e : Exposed k w Q) (early : w+11≤B)
    (bs : List Bool) (late : B+bs.length≤46) :
    avg (fun x => Masks.ind (Q x ∧ turns x B bs) *
      probability (joint k B r (held k f t g A D) S v ((Event.path k x).site B))) ≤
      probability Q / 2^bs.length *
      (probability (history (held k f t g A D)) * (∏ i∈S,fee t (B+(v i).lag) (v i).bits) *
      ∏ i∈S.erase a,excess t (B+(v i).lag) (stamp D i)) := by
  exact (cutWord k B bs w e early late _ (fun _ => probNN _)).trans
    (mul_le_mul_of_nonneg_left (jointPrice r v ha (stamp D)
      (fun i _ => freeze D vis time i) hj cut endTime) (div_nonneg (probNN _) (by positivity)))
#print axioms physicalVisits
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
