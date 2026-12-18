import Uniform2754ChainRepairOffered
import Uniform2754ChainRepairOpen
import Uniform2754ChainRepairQuoted
import Uniform2754ChainRepairWindow36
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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Forty
open Visits

def dues (N : ℕ) (A : Finset (Fin n)) (v : DrawRanks n) (r : Fin n → Run) :=
  shares A r * endFare (final r).card (N-A.card) (holes 40 v A r).toFinset.card

def row (N : ℕ) (A K : Finset (Fin n)) (v : DrawRanks n) :=
  ∑ r∈incomingRuns A K,dues N A v r

def demand (T : Finset (Fin n)) (v : DrawRanks n) :=
  ∑ K∈T.powerset,∑ X∈(T \ K).powerset,row T.card (K∪X) K v

def due (i l : ℕ) := firstFare i l 0

theorem charge (T K X : Finset (Fin n)) (p : X⊆T \ K) :
    avg (row T.card (K∪X) K)=uniformPrice 10 (asAsk endFare) T.card K.card X.card := by
  have h := quantitative 10 (asAsk endFare) T.card (show K⊆K∪X from subset_union_left)
  rw [card_union_of_disjoint (disjoint_sdiff.mono_right p),Nat.add_sub_cancel_left] at h
  exact h

theorem partialDue (T K : Finset (Fin n)) (p : K⊆T) :
    avg (fun v => ∑ X∈(T \ K).powerset,row T.card (K∪X) K v) = terminalFee T K due := by
  rw [avgLinear _ (fun X => row T.card (K∪X) K),terminalFee,if_pos p,
    due,firstFare,kernel,Nat.add_sub_of_le (card_le_card p),sum_powerset,card_sdiff_of_subset p]
  refine sum_congr rfl fun d _ => ?_
  calc
    _ = ∑ _X∈(T \ K).powersetCard d,uniformPrice 10 (asAsk endFare) T.card K.card d := by
      refine sum_congr rfl fun X h => ?_
      obtain ⟨b,t⟩ := mem_powersetCard.mp h
      rw [charge _ _ _ b,t]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,card_sdiff_of_subset p];simp only [Nat.zero_add]

theorem pooled (T : Finset (Fin n)) : avg (demand T) = allocate due T.card := by
  unfold demand
  rw [avgLinear T.powerset (fun K v => ∑ X∈(T \ K).powerset,row T.card (K∪X) K v),←book T]
  exact sum_congr rfl fun K p => partialDue T K (mem_powerset.mp p)
#print axioms pooled
end Forty
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Forty
private theorem chainReach {x y z : ℤ} {m n : ℕ}
    (a : Geometry.reaches x m y) (b : Geometry.reaches y n z) : Geometry.reaches x (m+n) z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨v,l,u,e⟩ := a
    exact ⟨v,l,u,Eq.trans e (zeroReach b)⟩
  | succ n ih =>
    obtain ⟨v,d,t,c,e⟩ := oneStep.mp b
    exact oneStep.mpr ⟨v,d,ih t,c,e⟩

open PhysicalRanks Paired
variable {b : Bucket n}
def awake40 (k : Fin 3) (x : Ticket) (b : Bucket n) (i : Fin n) :=
    ∃ d : Fin 8, 4≤d.val ∧ Reentry.event (Event.path k (b i)) (Event.path k x) (36+d.val) ≠ .silent

def selected40 (k : Fin 3) (x : Ticket) (b : Bucket n) (l : Rows (Fin n))
    (f : Fin 4 → Fin n) (i : Fin n) :=
    awake40 k x b i ∨ (∃ d : Fin 8, 4≤d.val ∧ ∃ m∈l d,m.key=i) ∨ ∃ d,f d=i

def pinned40 (k : Fin 3) (x : Ticket) (b : Bucket n) (T : Finset (Fin n)) :=
  ∃ l : Rows (Fin n), ∃ f : Fin 4 → Fin n,
    exactRows (Event.path k ∘ b) (Event.path k x) (Wide.Repair.ranks b x) l ∧
    (∀ d, Masks.supplies (Event.terminal k (b (f d))) (Event.terminal k x) d) ∧
    T = univ.filter (selected40 k x b l f)

theorem anchor (h : Event.regular k b x) :
    ∃ T : Finset (Fin n),T.Nonempty ∧ pinned40 k x b T := by
  have get (d : Fin 4) : ∃ i,Masks.supplies (Event.terminal k (b i)) (Event.terminal k x) d :=
    (Masks.splitGuard _ _).mp h.2 d
  choose f good using get
  have yes (i : Fin 8) : Joined (paths (Event.path k ∘ b)) (45-(36+i.val)) (36+i.val+1)
      (Sibling (Event.path k x) (36+i.val)) ∨
      covered (Event.path k x) (Event.path k ∘ b) (Wide.Repair.ranks b x) (36+i.val) := by
    rcases h.1 (36+i.val) (by omega) with j|m
    · exact Or.inl j
    exact Or.inr (Or.inr m)
  obtain ⟨l,e⟩ := visitRows yes
  exact ⟨_,⟨f 0,mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr ⟨0,rfl⟩)⟩⟩,l,f,e,good,rfl⟩

theorem lateStamp {d : Fin 8} (l : B≤36+d.val) (h : outerAt a w 36 d.val) : visible B w a := by
  obtain ⟨j,hj,g,x,b,hx,_,u⟩ := h
  let i := 36+d.val
  let f := Reentry.Partial.frame w i
  let c := if f.reverse then size j-1-x else x
  let y := size j * (f.site.val : ℤ) + c
  let z : Site := ⟨(y%2049).toNat,by omega⟩
  have hv := size_pos j
  have e₁ : Geometry.reaches (w.site B).val (i+1-B) f.site.val :=
    next (w:=w) (s:=w.site i) (b:= !(w.dir i)) (by unfold i;omega)
      (by simpa only [Nat.add_sub_of_le (show B ≤ i by unfold i;omega)] using
        tapeReach w.site w.dir w.follows B (i-B))
  have e₂ : Geometry.reaches f.site.val j z.val := by
    refine ⟨c,?_,?_,?_⟩
    · unfold c;split <;> omega
    · unfold c;split <;> omega
    change Geometry.same y ((y%2049).toNat:ℤ)
    unfold Geometry.same;omega
  refine Or.inr ⟨i+1+j,by unfold i;omega,by unfold i;omega,z,?_,?_⟩
  · rw [show i+1+j-B=i+1-B+j by unfold i;omega]
    exact chainReach e₁ e₂
  change f.atSite j (a.site (i+1+j)) (1024+x) at u
  cases r : f.reverse
  · left
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,Bool.false_eq_true,if_false,Geometry.same] at u ⊢
    omega
  · right
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,if_true,Geometry.same] at u ⊢
    omega

theorem captured {T : Finset (Fin n)} (h : pinned40 k x b T) (l : B≤40) (i : Fin n) (m : i∈T) :
    visible B (Event.path k x) (Event.path k (b i)) := by
  obtain ⟨L,f,e,y,rfl⟩ := h
  rcases (mem_filter.mp m).2 with ⟨d,lo,c⟩|⟨d,lo,t,v,rfl⟩|⟨d,rfl⟩
  · by_contra bad
    have neq : (Event.path k (b i)).site (36+d.val) ≠ (Event.path k x).site (36+d.val) :=
      fun p => bad (together (by omega) (by omega) p)
    have diff (a u) : step ((Event.path k (b i)).site (36+d.val)) a ≠
        step ((Event.path k x).site (36+d.val)) u :=
      fun p => bad (localHit (by omega) (by omega) (aliasNeeded neq p))
    exact c (by simp [Reentry.event,emit,neq,diff])
  · rcases e d with a|a
    · rw [a.2] at v;contradiction
    exact lateStamp (d:=d) (by omega) (lastMark a.2 v)
  exact byProbe (by omega) (q:=.last d) trivial (y d)

def on40 (n : ℕ) (k : Fin 3) : Anchor n k 40 :=
  ⟨pinned40 k,fun _ _ h => anchor h,fun _ _ _ h => captured h le_rfl⟩

variable {u t : ℕ}
theorem illuminated (p : exposedAt 40 w a t) : lit (w.site 40) 40 a t := by
  have zero (x : Site) (t : ℕ) : AnyCut.normal 0 40 t x=x := by
    apply Fin.ext
    simp only [AnyCut.normal,siteAt,Fin.val_zero,Nat.cast_zero,mul_zero,sub_zero]
    omega
  have e := normalized (a':=a) p le_rfl (by have := p.2.1;omega) (zero _ _).symm
  rw [zero] at e
  exact e


theorem quiet (e : lit (w.site 40) 40 a u) (l : 40≤t) (y : t<46) (p : t<u) :
    Reentry.event a w t=.silent := by
  by_contra bad
  obtain ⟨q,qt,qe⟩ := shows bad l (by omega)
  have := lit.unique e (illuminated qe)
  omega

structure Match (z : Site) (a w a' w' : Contacts.Path) (u : ℕ) : Prop where
  top : u≤45
  early : lit (w.site 40) 40 a u
  mirror : lit (w'.site 40) 40 a' u
  post : ∀ t,u≤t → t<46 → copies a a' z 40 t
  base : ∀ t,40≤t → t<46 → copies w w' z 40 t

theorem matching {v : Role} {i : Fin n} {r : Draw n} (h : contact k 40 x (b i) v)
    (ca : exposes v.bits (r.2 i) ≠ 0) (ta : exposes (readBits x 40 (46-40)) r.1 ≠ 0) :
    Match ((Event.path k x).site 40) (Event.path k (b i)) (Event.path k x)
      (simulated 40 (r.2 i) v) (target 40 r) (40+v.lag) := by
  have a : tracks k ((Event.path k x).site 40) 40 v (b i) := ⟨h.1.2.1,h.2⟩
  have eq : (target 40 r).site 40=siteAt 0 := right _ _ _
  refine ⟨h.1.1,actualLit (by decide) h,?_,
    fun _ g m => followsRole a ca g m,fun _ g m => followsTarget (r:=r) k ta g m⟩
  rw [eq]
  exact lastLit (by decide) h.1

namespace Match
variable {a' w' : Contacts.Path} {u : ℕ} {z : Site}
theorem eventEq (p : Match z a w a' w' u) (lo : 40≤t) (hi : t<46) :
    Reentry.event a' w' t=Reentry.event a w t := by
  rcases le_or_gt u t with h|h
  · exact copies.event lo (p.post _ h hi) (p.base _ lo hi)
  exact (quiet p.mirror lo hi h).trans (quiet p.early lo hi h).symm

open PhysicalRanks
theorem guardEq (p : Match z a w a' w' u) (x y : GuardWord) (i : Fin 4) :
    Masks.supplies (endAt a' x) (endAt w' y) i ↔ Masks.supplies (endAt a x) (endAt w y) i :=
  endMatch (by decide : 40≤44) (p.post _ p.top (by decide))
    (p.base _ (by decide) (by decide)) (p.base _ (by decide) (by decide))
    (p.eventEq (by decide) (by decide)) x y i

theorem marker {j : ℕ} {x : ℤ} (p : Match z a w a' w' u) (lo : 40≤t)
    (hi : t+1+j≤45) (m : markAt a w t j x) (g : x<size j) :
    markAt a' w' t j x := by
  have d := (lit.unique p.early (illuminated (outerShows m lo hi g))).le
  have e := (p.post _ d (Nat.lt_succ_of_le hi)).1
  exact ⟨m.1,m.2.1,((p.base _ lo (by omega)).siteRelative lo e _).mpr m.2.2⟩
#print axioms marker
#print axioms guardEq
end Match
end Coins.Forty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Forty
open PhysicalRanks Paired
variable {q z : ℕ} {i : Fin n} {b : Bucket n} {t : ℕ} {v : DrawRanks n}
    {r : Draw n} {T U : Finset (Fin n)} {e : Plan.Key n}

def awake (w : Contacts.Path) (a : Fin n → Contacts.Path) (i : Fin n) :=
  ∃ d : Fin 8, 4≤d.val ∧ Reentry.event (a i) w (36+d.val) ≠ .silent

structure Finish (w : Contacts.Path) (a : Fin n → Contacts.Path) (v : DrawRanks n)
    (T : Finset (Fin n)) (l : Rows (Fin n)) (f : Fin 4 → Fin n) : Prop where
  layout : pattern l ∈ Reentry.Partial.layouts (Reentry.Partial.counts l)
  keys : Function.Injective (fun x : Slot l => (item l x).key)
  gaps : ∀ d : Fin 8,∀ _ : 4≤d.val, Reentry.Partial.counts l d=0 ↔ heard a w v T (36+d.val)
  markers : ∀ d : Fin 8,4≤d.val → ∀ m∈l d,m.i ≤ 8-d.val ∧ m.x≤ size m.i/2 ∧
      markAt (a m.key) w (36+d.val) m.i m.x
  marked : ∀ d : Fin 8,4≤d.val → ∀ m∈l d,m.key∈T
  active : ∀ i∈T, awake w a i ∨ (∃ d : Fin 8,4≤d.val ∧ ∃ m∈l d,m.key=i) ∨ ∃ d,f d=i
  team : ∀ d,f d∈T ∧ Masks.supplies (endAt (a (f d)) (column (v.2 (f d)))) (endAt w (column v.1)) d

theorem finishRows {l : Rows (Fin n)} {f : Fin 4 → Fin n}
    (rows : exactRows (Event.path k ∘ b) (Event.path k x) (Wide.Repair.ranks b x) l)
    (m : ∀ d, Masks.supplies (Event.terminal k (b (f d))) (Event.terminal k x) d)
    (pick : T=univ.filter (selected40 k x b l f))
    {a : Fin n → Contacts.Path} {w : Contacts.Path}
    (u : sameLate (40/4) x.2 v.1)
    (data : ∀ j∈T, sameLate (40/4) (b j).2 (v.2 j) ∧
      ∃ s, Match ((Event.path k x).site 40) (Event.path k (b j)) (Event.path k x) (a j) w s) :
    Finish w a v T l f := by
  have sub (i) (p : selected40 k x b l f i) : i∈T :=
    pick.symm ▸ mem_filter.mpr ⟨mem_univ _,p⟩
  have seen (d : Fin 8) (d0 : 4≤d.val) (t) (j : t∈l d) : t.key∈T := sub _ (Or.inr (Or.inl ⟨_,d0,_,j,rfl⟩))
  have exactSlot (d : Fin 8) (d0 : 4≤d.val) (i) (j : i∈T) :
      sends (a i) w (36+d.val) (digit v.1 (36+d.val)) (digit (v.2 i) (36+d.val)) ↔
      sends (Event.path k (b i)) (Event.path k x) (36+d.val)
        (Event.digits x (36+d.val)) (Event.digits (b i) (36+d.val)) := by
    obtain ⟨z,_,p⟩ := data _ j
    rw [sends,sends,p.eventEq (by omega) (by omega),laterDigit u (by omega),laterDigit z (by omega)]
  refine ⟨rows.layout.1,rows.keys,?_,?_,seen,?_,?_⟩
  · intro d d0
    rw [rows.layout.2,covered_iff]
    constructor
    · rintro ⟨i,p⟩
      have k : i∈T := sub i (Or.inl ⟨d,d0,by
        intro h
        rw [sends,h] at p
        exact Nat.not_lt_zero _ p⟩)
      exact ⟨i,k,(exactSlot d d0 i k).mpr p⟩
    rintro ⟨i,j,p⟩
    exact ⟨i,(exactSlot d d0 i j).mp p⟩
  · intro d d0 t j
    rcases rows d with h|h
    · rw [h.2] at j;contradiction
    obtain ⟨l,r,g⟩ := halfSmall h.2 j
    obtain ⟨_,_,p⟩ := data _ (seen _ d0 _ j)
    have := size_pos t.i
    exact ⟨l,g,p.marker (by omega) (by omega) r (by omega)⟩
  · intro i p
    obtain ⟨_,_,h⟩ := data _ p
    rcases (mem_filter.mp (show i∈univ.filter (selected40 k x b l f) by rwa [←pick])).2 with
      ⟨d,d0,g⟩|m
    · exact Or.inl ⟨d,d0,by rwa [h.eventEq (by omega) (by omega)]⟩
    exact Or.inr m
  intro d
  have j : f d ∈ T := sub _ (Or.inr (Or.inr ⟨d,rfl⟩))
  obtain ⟨r,_,p⟩ := data _ j
  exact ⟨j,by rw [columnEq r,columnEq u,p.guardEq];exact m d⟩


def runEnd (T : Finset (Fin n)) (y : Round n) :=
  ∃ l f, Finish (goal 40 y.2.1) (play ∘ y.2.2) y.1 T l f

theorem decoded40 (T : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (a : Fin n → Seed)
    (h : decoded (on40 n k) T v t a) : runEnd T (v,t,a) := by
  obtain ⟨r,e,⟨x,b,s,l,m,p,_⟩,u,rfl⟩ := h
  obtain ⟨L,f,g,z,w⟩ := s
  refine ⟨L,f,finishRows g z w l ?_⟩
  intro i j
  have y := seen u
  have h : exposes (readBits x 40 (46-40)) t≠0 := by rw [←m];exact y.1
  refine ⟨(p i j).1,40+(e.2 i).lag,?_⟩
  change Match _ _ _ (play (place 40 T r e i)) _ _
  simp only [place,if_pos j]
  exact matching (r:=(t,r)) (p i j).2.1 (y.2 i j) h
#print axioms decoded40
end Coins.Forty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Forty
open Polynomial

def blankAt (M : Finset (Fin 4)) (d : Fin 8) := d ∉ M.image upper8
theorem missEq (M : Finset (Fin 4)) : miss8 (blankAt M)=M.card := by
  have e : (univ.filter fun i => ¬blankAt M i)=M.image upper8 := by
    ext; simp [blankAt]
  rw [miss8,e,card_image_of_injective]
  exact fun i j h => Fin.ext (by have q := congrArg Fin.val h;simp [upper8] at q;omega)

def shapes (M : Finset (Fin 4)) (z : ℕ) : Finset (Fin 8 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 8 => range (z+1))).filter fun m =>
    z=(∑ i,m i) ∧ (∀ i, m i=0 ↔ blankAt M i)

theorem shapesEq (M : Finset (Fin 4)) (z : ℕ) :
    (∑ m∈shapes M z,variants m)*z.factorial = polyPrice z M.card := by
  rw [←missEq M,polyPrice,prodShape,finsetSum_coeff,shapes,sum_filter]
  apply congrArg (· * z.factorial)
  apply sum_congr rfl
  intro a _
  rw [shapeProduct]
  split_ifs <;> simp_all [coeff_monomial,eq_comm]

abbrev Assign (n : ℕ) := Fin n → Option Pin

def rowPlans (w : Contacts.Path) (D : Finset (Fin n)) (m : Fin 8 → ℕ) : Finset (Assign n) :=
  ((Reentry.Partial.layouts m) ×ˢ (univ:Finset (Index8 m ↪ ↥D))).image fun k =>
    labels (injectSpare D k.2) (fromPattern w k.1)

theorem rowsLe (w : Contacts.Path) (D : Finset (Fin n)) (m : Fin 8 → ℕ)
    (e : D.card=∑ i,m i) : (rowPlans w D m).card ≤ variants m * D.card.factorial := by
  refine card_image_le.trans ?_
  rw [card_product,card_univ,Fintype.card_embedding_eq,Fintype.card_coe]
  have h : Fintype.card (Index8 m)=D.card := by simp [Index8,e,Fintype.card_sigma]
  rw [h,Nat.descFactorial_self]
  exact Nat.mul_le_mul_right _ (layoutBound m)

def plans (w : Contacts.Path) (M : Finset (Fin 4)) (D : Finset (Fin n)) :=
  (shapes M D.card).biUnion (rowPlans w D)

theorem cards (w : Contacts.Path) (M : Finset (Fin 4)) (D : Finset (Fin n)) :
    (plans w M D).card ≤ polyPrice D.card M.card := by
  rw [←shapesEq,sum_mul]
  exact card_biUnion_le.trans (sum_le_sum fun m h => rowsLe _ _ _ (mem_filter.mp h).2.1)

theorem assigned {w : Contacts.Path} {M : Finset (Fin 4)} {D : Finset (Fin n)}
    {l : Rows (Fin n)}
    (p : pattern l ∈ Reentry.Partial.layouts (Reentry.Partial.counts l))
    (g : ∀ i,Reentry.Partial.counts l i=0 ↔ blankAt M i)
    (e : Function.Injective (fun x : Slot l => (item l x).key))
    (h : ∀ j,j∈D ↔ ∃ i : Slot l,(item l i).key=j) :
    ∃ F∈plans w M D,∀ i : Slot l,F (item l i).key=some (stamped w l i) := by
  let f : Index8 (Reentry.Partial.counts l) ↪ ↥D :=
    ⟨fun i => ⟨_,(h _).mpr ⟨i,rfl⟩⟩,fun _ _ he => e (congrArg Subtype.val he)⟩
  have onto : Function.Surjective f := by
    intro j
    obtain ⟨i,y⟩ := (h _).mp j.property
    exact ⟨i,Subtype.ext y⟩
  have eq : D.card=∑ i,Reentry.Partial.counts l i := by
    have x := Fintype.card_congr (Equiv.ofBijective f ⟨f.injective,onto⟩)
    simpa [Index8,Fintype.card_sigma] using x.symm
  refine ⟨labels (injectSpare D f) (fromPattern w (pattern l)), mem_biUnion.mpr
    ⟨Reentry.Partial.counts l,mem_filter.mpr ⟨?_,eq,g⟩,
      mem_image.mpr ⟨(pattern l,f),mem_product.mpr ⟨p,mem_univ _⟩,rfl⟩⟩,?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    rw [mem_range,eq]
    exact Nat.lt_succ_of_le (single_le_sum (f:=Reentry.Partial.counts l) (fun _ _ => Nat.zero_le _) (mem_univ i))
  intro i
  rw [recoverPattern]
  exact (injectSpare D f).injective.extend_apply _ _ i
#print axioms assigned
end Forty
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

