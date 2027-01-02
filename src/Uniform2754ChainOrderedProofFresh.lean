import Uniform2754ChainOrderedProofStopped
import Uniform2754ChainLateProofPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {j : Fin 44} {k : Fin 3} {m : Fin 9} {n : ℕ} {g : List Tile}

def farAge (j : Fin 44) (i : ℕ) := min (43-j.val) (if i=0 then 9 else 10)
def used (g : List Tile) (i : Fin g.length) := (g.get i).1 +
  if i.val+1=g.length then 1 else 0
def fee (j : Fin 44) (g : List Tile) (i : Fin g.length) : ℚ :=
  1 / 2^(farAge j i.val-used g i)

theorem ages (h : ordered j m) (lo : 32 ≤ j.val) (hi : j.val ≤ 35)
    (a : g ∈ filtered k n j.val m) (i : Fin g.length) :
    used g i ≤ farAge j i.val ∧ j.val+1+used g i ≤ 43 ∧ farAge j i.val ≤ 10 := by
  unfold ordered at h
  rw [if_pos hi] at h
  have x := (nearSlot a (by omega)).1
  have z := ((mem_filter.mp a).2.1 _ (List.get_mem g i)).1
  unfold used farAge
  split_ifs <;> omega

def reads (j : Fin 44) (k : Fin 3) (r : Ticket) (g : List Tile)
    (B : Bool) (i : Fin g.length) (x : Ticket) :=
  Reentry.Uniform2754.HighSource.occupied k r j.val (g.get i) x ∧
    (i.val+1=g.length → Event.turn x (j.val+1+(g.get i).1)=B)

theorem readsFree (h : ordered j m) (lo : 32 ≤ j.val) (hi : j.val ≤ 35)
    (a : g ∈ filtered k n j.val m) (r : Ticket) (B : Bool) (i : Fin g.length) :
    Exposed k (j.val+1+used g i) (reads j k r g B i) := by
  have u := (ages h lo hi a i).2.1
  unfold used at *
  intro c hc l x b e
  obtain ⟨p,q⟩ := e
  refine ⟨?_,?_⟩
  · unfold Reentry.Uniform2754.HighSource.occupied
    rw [Wide.start _ _ _ _ (by omega) (by omega)]
    exact p
  intro v
  rw [if_pos v] at hc
  rw [Wide.before _ _ _ (by omega) (by omega)]
  exact q v

theorem reuseFee (h : ordered j m) (lo : 32 ≤ j.val) (hi : j.val ≤ 35)
    (a : g ∈ filtered k n j.val m) (H : Fin g.length → Ticket → Prop)
    (free : ∀ i, Exposed k (j.val+1+used g i) (H i))
    (S : Finset (Fin g.length)) (t : Fin g.length → ℕ) (x : Fin g.length → Site)
    (time : ∀ i ∈ S, j.val+1+farAge j i.val ≤ t i ∧ t i ≤ 46) :
    probability (fun X => Reentry.Uniform2754.HighSource.history H X ∧
      ∀ i ∈ S, (Event.path k (X i)).site (t i)=x i) ≤
    probability (Reentry.Uniform2754.HighSource.history H) * ∏ i ∈ S, fee j g i := by
  let P := fun i y => (Event.path k y).site (t i)=x i
  refine le_trans ?_ (historyHit S S (Subset.refl _) H P (fee j g) ?_)
  · apply probMono
    intro X e
    refine ⟨e.1, ?_⟩
    intro i hi
    have add (Q : Fin g.length → Ticket → Prop) (q : Q i (X i)) : i ∈ liveSet S Q X := mem_filter.mpr ⟨hi,q⟩
    exact add P (e.2 i hi)
  intro i hS
  obtain ⟨l,u⟩ := time i hS
  obtain ⟨s,_,b⟩ := ages h lo hi a i
  apply le_trans (pointAfter (free i) (by omega) u (x i))
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  unfold fee
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {j : Fin 44} {k : Fin 3} {m : Fin 9} {n : ℕ} {g : List Tile}

theorem paidBit (a : g ∈ filtered k n j.val m) (r : Ticket) (B : Bool) (i : Fin g.length) :
    let U := Reentry.Uniform2754.HighSource.occupied k r j.val (g.get i)
    probability (fun x => U x ∧ Event.turn x (j.val+1+(g.get i).1) = B) ≤
      probability U * (1/2) := by
  intro U
  have e := inTime a _ (List.get_mem g i)
  have free : Exposed k (j.val+1+(g.get i).1) U := by
    intro c hc l x b p
    unfold U Reentry.Uniform2754.HighSource.occupied
    rw [Wide.start _ _ _ _ hc (by omega)]
    exact p
  by_cases ex : ∃ y, U y
  · obtain ⟨y,h⟩ := ex
    exact bitAfter free (by omega) ((Event.path k y).site (j.val+1+(g.get i).1))
      (fun x hx => FrameOf.siteUnique (show (firstFrame k r j.val).atSite (g.get i).1 _ _ from hx) h) B
  have no := not_exists.mp ex
  simp [probability,no,Masks.ind,avgConst]

theorem paidHistory (a : g ∈ filtered k n j.val m) (size : 0 < g.length)
    (r : Ticket) (B : Bool) :
    probability (Reentry.Uniform2754.HighSource.history (reads j k r g B)) ≤
      probability (markers k r j.val g) * (1/2) := by
  let q : Fin g.length := ⟨g.length-1,by omega⟩
  have ql : q.val+1=g.length := by unfold q; simp;omega
  let H := fun i : Fin g.length => Reentry.Uniform2754.HighSource.occupied k r j.val (g.get i)
  let P := fun (i : Fin g.length) x => Event.turn x (j.val+1+(g.get i).1)=B
  have h := historyHit {q} {q} (Subset.refl _) H P (fun _ => 1/2)
      (fun i _ => paidBit a r B i)
  rw [prod_singleton] at h
  refine le_trans ?_ h
  apply probMono
  intro X e
  refine ⟨fun i => (e i).1,?_⟩
  intro i hi
  have add (Q : Fin g.length → Ticket → Prop) (v : Q i (X i)) : i ∈ liveSet {q} Q X :=
    mem_filter.mpr ⟨hi,v⟩
  exact add P ((e i).2 (by rw [mem_singleton.mp hi]; exact ql))

theorem paidReuse (h : ordered j m) (lo : 32 ≤ j.val) (hi : j.val ≤ 35)
    (a : g ∈ filtered k n j.val m) (r : Ticket) (B : Bool)
    (S : Finset (Fin g.length)) (t : Fin g.length → ℕ) (x : Fin g.length → Site)
    (time : ∀ i ∈ S, j.val+1+farAge j i.val ≤ t i ∧ t i ≤ 46) :
    probability (fun X => Reentry.Uniform2754.HighSource.history (reads j k r g B) X ∧
      ∀ i ∈ S, (Event.path k (X i)).site (t i)=x i) ≤
      probability (markers k r j.val g) * (1/2) * ∏ i ∈ S, fee j g i := by
  have hm : m.val < 8 := by unfold ordered at h;rw [if_pos hi] at h;omega
  have L := (nearSlot a hm).1
  apply le_trans (reuseFee h lo hi a _ (readsFree h lo hi a r B) S t x time)
  exact mul_le_mul_of_nonneg_right (paidHistory a (by omega) r B)
    (prod_nonneg fun i _ => by unfold fee; positivity)
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

theorem stablePrefix (a : Fin n) : Exposed k (j+1) (v.H a) := by
  rcases mem_union.mp (v.all a) with m|m
  · rcases mem_union.mp m with r|u
    · exact (v.stable a r).later (v.valid a r).2.1
    rw [v.untouched a u]
    intro c _ l y z e
    have eq : Event.owner k (Wide.replace y c z)=Event.owner k y :=
      Fin.ext (congrArg (fun z : Fin 64 => z.val % Event.width k) (Wide.owner y c z))
    exact eq ▸ e
  exact v.stay a m

def marked (xs : List (Cover.Mark (Fin n))) (a : Fin n) (y : Ticket) :=
  v.H a y ∧ ∀ z ∈ xs, z.key=a → matchesAt k (Event.path k x) j z y

theorem historyMarked (xs : List (Cover.Mark (Fin n))) :
    Reentry.Uniform2754.HighSource.history (marked v xs) =
    fun c => Reentry.Uniform2754.HighSource.history v.H c ∧
      Reentry.Uniform2754.HighSource.shape k (Event.path k x) j xs c := by
  funext c
  apply propext
  exact ⟨fun h => ⟨fun a => (h a).1, fun z hz => (h z.key).2 z hz rfl⟩,
    fun e a => ⟨e.1 a,fun z hz eq => eq ▸ e.2 z hz⟩⟩

theorem markedBound (hh : h ≤ 11) (last : j+h ≤ 46)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs) :
    probability (Reentry.Uniform2754.HighSource.history (marked v xs)) ≤
    probability (Reentry.Uniform2754.HighSource.history v.H) * Reentry.Uniform2754.HighSource.sizeFactor xs.length *
      ∏ a ∈ owners xs, v.unit a := by
  rw [historyMarked]
  exact v.upper hh last hb e xs (fun _ h => h)

theorem markedFree (e : realization k x j h b xs) (last : j+h ≤ 46)
    (a : Fin n) (d : ℕ) (bound : ∀ z ∈ xs, z.key=a → z.i ≤ d) :
    Exposed k (j+1+d) (marked v xs a) := by
  intro c hc l y z t
  refine ⟨stablePrefix v a c (by omega) l y z t.1,?_⟩
  intro p hp eq
  have := bound p hp eq
  have le : p.i < h := (Cover.Band.Trail.after _ e _ hp).1.1
  unfold matchesAt
  rw [Wide.start _ _ _ _ (by omega) (by omega)]
  exact t.2 p hp eq
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

structure Clock (xs : List (Cover.Mark (Fin n))) where
  near : Cover.Mark (Fin n)
  mem : near ∈ xs
  depth : Fin n → ℕ
  cap : ∀ z ∈ xs, z.i ≤ depth z.key
  endDepth : depth near.key = near.i

def Clock.start (c : Clock xs) (a : Fin n) := c.depth a + if a=c.near.key then 1 else 0

def issued (c : Clock xs) (B : Bool) (a : Fin n) (y : Ticket) :=
  marked v xs a y ∧ (a=c.near.key → Event.turn y (j+1+c.near.i)=B)

theorem issuedFree (c : Clock xs) (B : Bool) (e : realization k x j h b xs) (last : j+h ≤ 45)
    (a : Fin n) : Exposed k (j+1+c.start a) (issued v c B a) := by
  have p := markedFree v e (by omega) a (c.depth a)
    (fun z hz q => q ▸ c.cap z hz)
  intro s hs l y z u
  refine ⟨p s (by unfold Clock.start at hs;omega) _ _ _ u.1,?_⟩
  intro m
  have ai : c.near.i < h := (Cover.Band.Trail.after _ e _ c.mem).1.1
  rw [Clock.start,if_pos m,m,c.endDepth] at hs
  rw [Wide.before _ _ _ (by omega) (by omega)]
  exact u.2 m

theorem issuedHalf (c : Clock xs) (B : Bool) (e : realization k x j h b xs) (last : j+h ≤ 45) :
    probability (Reentry.Uniform2754.HighSource.history (issued v c B)) ≤
    probability (Reentry.Uniform2754.HighSource.history (marked v xs)) * (1/2) := by
  let a := c.near.key
  let P := fun (_ : Fin n) y => Event.turn y (j+1+c.near.i)=B
  let H := marked v xs
  have hit : probability (fun y => H a y ∧ P a y) ≤ probability (H a) * (1/2) := by
    by_cases ex : ∃ y, H a y
    · obtain ⟨y,q⟩ := ex
      have u : c.near.i < h := (Cover.Band.Trail.after _ e _ c.mem).1.1
      have s := markedFree v e (by omega) a c.near.i
        (fun z hz m => (c.cap z hz).trans_eq (by rw [m];exact c.endDepth))
      refine bitAfter s (by omega) ((Event.path k y).site (j+1+c.near.i)) ?_ B
      intro z hz
      have eye := hz.2 c.near c.mem rfl
      have eye' := q.2 c.near c.mem rfl
      unfold matchesAt at eye eye'
      exact FrameOf.siteUnique eye eye'
    simp [probability,not_exists.mp ex,Masks.ind,avgConst]
  have y := historyHit {a} {a} (Subset.refl _) H P (fun _ => 1/2)
    (fun i hi => (mem_singleton.mp hi).symm ▸ hit)
  rw [prod_singleton] at y
  apply le_trans _ y
  apply probMono
  intro X u
  refine ⟨fun i => (u i).1,?_⟩
  intro i hi
  have add (Q : Fin n → Ticket → Prop) (v : Q i (X i)) : i ∈ liveSet {a} Q X :=
    mem_filter.mpr ⟨hi,v⟩
  exact add P ((u i).2 (mem_singleton.mp hi))
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

theorem buildClock (e : realization k x j h b xs) (hh : h ≤ 11) (hl : xs.length ≤ 11)
    (near : Cover.Mark (Fin n)) (hm : near ∈ xs) :
    ∃ c : Clock xs, c.near=near ∧ ∀ z ∈ xs, c.depth z.key=z.i := by
  have eq (z : Cover.Mark (Fin n)) (hz : z ∈ xs) : heads xs z.key=z := by
    have q := headSpec z.key (owns hz)
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp q.1
    obtain ⟨u,hu⟩ := List.mem_iff_get.mp hz
    have p : a=u := Cover.distinct e hh hl (show (xs.get a).key = (xs.get u).key by
      rw [ha,hu]; exact q.2.1)
    exact ha.symm.trans ((congrArg xs.get p).trans hu)
  refine ⟨⟨near,hm,fun a => (heads xs a).i,fun z hz => ?_,?_⟩, rfl, ?_⟩
  · rw [eq z hz]
  · rw [eq near hm]
  intro z hz
  exact congrArg Cover.Mark.i (eq z hz)

def recent (c : Clock xs) (D : Fin n → ℕ) (a : Fin n) :=
  1 / (2:ℚ)^(min 11 (D a-c.start a))

def slot (c : Clock xs) (B : Bool) (S : Finset (Fin n)) (T : Fin n → ℕ) (Y : Fin n → Site)
    (b : Bucket n) :=
  Reentry.Uniform2754.HighSource.history (issued v c B) b ∧
  ∀ a ∈ S, (Event.path k (b a)).site (T a)=Y a

theorem slotBound (c : Clock xs) (B : Bool) (S : Finset (Fin n)) (D T : Fin n → ℕ)
    (Y : Fin n → Site) (hh : h ≤ 11) (last : j+h ≤ 45)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs)
    (ok : ∀ a ∈ S, c.start a ≤ D a ∧ j+1+D a ≤ T a ∧ T a ≤ 46) :
    probability (slot v c B S T Y) ≤
      probability (Reentry.Uniform2754.HighSource.history v.H) * Reentry.Uniform2754.HighSource.sizeFactor xs.length *
      (∏ a ∈ owners xs, v.unit a) * (1/2) * ∏ a ∈ S, recent c D a := by
  let P := fun a y => (Event.path k y).site (T a)=Y a
  have each (a : Fin n) (m : a ∈ S) :
      probability (fun y => issued v c B a y ∧ P a y) ≤
      probability (issued v c B a) * recent c D a := by
    obtain ⟨l,u,t⟩ := ok a m
    apply le_trans (pointAfter (issuedFree v c B e last a) (by omega) t (Y a))
    apply mul_le_mul_of_nonneg_left _ (probNN _)
    unfold recent
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine le_trans ?_ ((historyHit S S (Subset.refl _) _ P _ each).trans
    (mul_le_mul_of_nonneg_right ((issuedHalf v c B e last).trans
      (mul_le_mul_of_nonneg_right (markedBound v hh (by omega) hb e) (by norm_num))) 
      (prod_nonneg fun a _ => by unfold recent; positivity)))
  apply probMono
  intro X u
  refine ⟨u.1,?_⟩
  intro i hi
  have add (Q : Fin n → Ticket → Prop) (w : Q i (X i)) : i ∈ liveSet S Q X :=
    mem_filter.mpr ⟨hi,w⟩
  exact add P (u.2 i hi)
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


theorem unused (c : Clock xs) (B : Bool) (a : Fin n) (ha : a ∉ owners xs) :
    issued v c B a = v.H a := by
  funext y
  apply propext
  refine ⟨fun p => p.1.1, fun p => ⟨⟨p, ?_⟩, ?_⟩⟩
  · exact fun z hz q => (ha (q ▸ owns hz)).elim
  · exact fun q => (ha (q.symm ▸ owns c.mem)).elim

def begins (a : Fin n) := if a ∈ v.R then v.r a else if a ∈ v.U then 0 else j+1

theorem freeFresh (a : Fin n) : Exposed k (begins v a) (v.H a) := by
  unfold begins
  split
  · exact v.stable a ‹_›
  split
  · rw [v.untouched a ‹_›]
    intro c _ l y z e
    have eq : Event.owner k (Wide.replace y c z)=Event.owner k y :=
      Fin.ext (congrArg (fun z : Fin 64 => z.val % Event.width k) (Wide.owner y c z))
    exact eq ▸ e
  exact stablePrefix v a

def bill (a : Fin n) (t : ℕ) := (2:ℚ)^(11-(t-begins v a)) / 2048

theorem freshPoint (c : Clock xs) (B : Bool) (a : Fin n) (ha : a ∉ owners xs)
    (t : ℕ) (y : Site) (hi : t ≤ 46) (lo : begins v a ≤ t) :
    probability (fun z => issued v c B a z ∧ (Event.path k z).site t=y) ≤
    probability (issued v c B a) * bill v a t := by
  rw [unused v c B a ha]
  exact releasedPoint k hi y _ ⟨lo, freeFresh v a⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
