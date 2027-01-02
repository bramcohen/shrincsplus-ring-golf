import Uniform2754ChainOrderedProofBit
import Uniform2754ChainLateProofPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
section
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
#print axioms markedBound
#print axioms markedFree
end

section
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
#print axioms issuedHalf
end

section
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
#print axioms slotBound
end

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
#print axioms freshPoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
