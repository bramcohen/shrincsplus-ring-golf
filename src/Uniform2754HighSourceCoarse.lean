import Uniform2754HighSourceFamily
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
section
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
abbrev Mode (i : ℕ) := Option (Option (Fin i × Bool))
def time {i : ℕ} : Mode i → ℕ
  | some (some (j,_)) => j.val+1
  | _ => i+1
def gap {i : ℕ} : Mode i → ℤ
  | some (some (_,true)) => 1
  | _ => -1

def follows (k : Fin 3) (x y : Ticket) (t : ℕ) :=
  ∀ j ≤ t, (Event.path k y).site j=(Event.path k x).site j

def track (k : Fin 3) (x : Ticket) (i : ℕ) (m : Mode i) (y : Ticket) :=
  match m with
  | none => Event.owner k y ≠ Event.owner k x
  | some none => follows k x y (i+1) ∧ Event.digits y i < Event.digits x i
  | some (some (j,b)) => follows k x y j.val ∧
      (releaseFrame (Event.path k x) i (j.val+1)).atSite 0 ((Event.path k y).site (j.val+1))
        (if b then 1 else -1)

variable (k : Fin 3) (x y : Ticket) (i : ℕ)
theorem nearDeparture (j : ℕ) (same : (Event.path k y).site j=(Event.path k x).site j)
    (diff : (Event.path k y).site (j+1)≠(Event.path k x).site (j+1)) :
    ∃ b : Bool, (releaseFrame (Event.path k x) i (j+1)).atSite 0
      ((Event.path k y).site (j+1)) (if b then 1 else -1) := by
  have d : (Event.path k y).dir j ≠ (Event.path k x).dir j := by
    intro h
    apply diff
    rw [Path.follows,Path.follows,same,h]
  refine ⟨if !(Event.path k x).dir i then (Event.path k x).dir j else (Event.path k y).dir j,?_⟩
  unfold releaseFrame FrameOf.atSite Geometry.same
  dsimp only
  rw [Path.follows,Path.follows,same]
  cases hx : (Event.path k x).dir j <;> cases hy : (Event.path k y).dir j <;>
    cases b : (Event.path k x).dir i <;>
    simp [hx,hy,orient,step,size] at d ⊢

theorem departure (same : Event.owner k y=Event.owner k x) (u : ℕ) (hu : u ≤ i)
    (diff : (Event.path k y).site u≠(Event.path k x).site u) :
    ∃ m : Mode i, track k x i m y := by
  let p := fun j => (Event.path k y).site j ≠ (Event.path k x).site j
  have nz : ∃ j, p j := ⟨u,diff⟩
  have h := Nat.find_spec nz
  have limit := Nat.find_min' nz (show p u from diff)
  have zero : ¬p 0 := fun e => e (Fin.ext (congrArg (@Fin.val (Event.width k)) same))
  have pos : 0 < Nat.find nz := by
    by_contra! z
    rw [show Nat.find nz=0 by omega] at h
    contradiction
  let j := Nat.find nz-1
  have past : follows k x y j := by
    intro l hl
    exact not_ne_iff.mp (Nat.find_min nz (by unfold j at hl;omega))
  have q : p (j+1) := by rw [show j+1=Nat.find nz by unfold j;omega];exact h
  obtain ⟨b,e⟩ := nearDeparture k x y i j (past j le_rfl) q
  exact ⟨some (some (⟨j,by unfold j;omega⟩,b)),past,e⟩

theorem trackExists {n : ℕ} (a : Bucket n) (deep : deepAt i k n a x)
    (l : Fin n) : ∃ m : Mode i, track k x i m (a l) := by
  by_cases same : Event.owner k (a l)=Event.owner k x
  · by_cases g : follows k x (a l) i
    · have matchDir : (Event.path k (a l)).dir i=(Event.path k x).dir i := by
        by_contra z
        have q : (Event.path k (a l)).dir i = !((Event.path k x).dir i) := by
          revert z
          cases (Event.path k (a l)).dir i <;> cases (Event.path k x).dir i <;> decide
        apply deep.2.2.1
        left
        refine ⟨l,?_⟩
        change (Event.path k (a l)).site (i+1)=Sibling (Event.path k x) i
        rw [Path.follows,g i le_rfl,q]
        rfl
      refine ⟨some none,?_,?_⟩
      · intro j hj
        rcases Nat.eq_or_lt_of_le hj with rfl|h
        · rw [Path.follows,Path.follows,g i le_rfl,matchDir]
        exact g j (by omega)
      apply lt_of_not_ge
      intro z
      apply deep.2.2.1
      right
      refine ⟨l,?_,z⟩
      change step ((Event.path k (a l)).site i) (!((Event.path k (a l)).dir i))=Sibling (Event.path k x) i
      rw [g i le_rfl,matchDir]
      rfl
    unfold follows at g
    push Not at g
    obtain ⟨u,b,d⟩ := g
    exact departure k x (a l) i same u b d
  exact ⟨none,same⟩
#print axioms trackExists
end

open scoped Classical
variable (k : Fin 3) (x : Ticket) (i : ℕ)

theorem trackKeep (m : Mode i) {y z : Ticket}
    (o : Event.owner k z=Event.owner k y) (rank : Event.digits z=Event.digits y)
    (sites : ∀ u ≤ time m, (Event.path k z).site u=(Event.path k y).site u)
    (q : track k x i m y) : track k x i m z := by
  rcases m with _|(_|⟨j,b⟩)
  · rw [track,o];exact q
  · change follows k x z (i+1) ∧ Event.digits z i < Event.digits x i
    rw [rank]
    exact ⟨fun u h => (sites u h).trans (q.1 u h),q.2⟩
  rw [track,sites (j.val+1) le_rfl]
  exact ⟨fun u h => (sites u (Nat.le_succ_of_le h)).trans (q.1 u h),q.2⟩

theorem timeBound (m : Mode i) : time m ≤ i+1 := by
  rcases m with _|(_|⟨j,b⟩) <;> simp [time]

theorem trackOpen (hi : i<44) (m : Mode i) : Exposed k (i+1) (track k x i m) := by
  intro a h n y b e
  refine trackKeep k x i m ?_ ?_ ?_ e
  · exact Fin.ext (congrArg (fun z : Fin 64 => z.val % Event.width k) (Wide.owner y a b))
  · unfold Event.digits
    rw [Wide.ranks]
  intro u v
  have t := timeBound i m
  exact Wide.start k y a b (by omega) (by omega)

theorem trackStable (hi : i<44) (m : Mode i) {t : ℕ} (lo : i+1≤t) :
    stableUntil k (time m) t (track k x i m) := by
  intro y b q
  refine trackKeep k x i m ?_ ?_ ?_ q
  · change (draw k (Window.rewriteBits k (t-min 11 (t-time m)) y b)).1.1=(draw k y).1.1
    rw [Window.rewriteBits,Equiv.apply_symm_apply]
    rfl
  · have a : (draw k (Window.rewriteBits k (t-min 11 (t-time m)) y b)).2.1 = (draw k y).2.1 := by
      rw [Window.rewriteBits,Equiv.apply_symm_apply]
    exact congrArg Paths.ordinary a
  intro u v
  have w := timeBound i m
  rw [←drawSite k _ _ (by omega : u≤44),Window.rewriteBits,Equiv.apply_symm_apply,
    Window.patchStart k _ _ _ _ (by omega),drawSite k _ _ (by omega : u≤44)]

theorem trackValid (m : Mode i) (u : m≠none) (c : m≠some none) :
    1≤time m ∧ time m ≤ i ∧ -4≤gap m ∧ gap m≤4 := by
  rcases m with _|(_|⟨j,b⟩)
  · contradiction
  · contradiction
  cases b <;> simp [time,gap] <;> omega

theorem trackSite (m : Mode i) (u : m≠none) (c : m≠some none) (y : Ticket)
    (q : track k x i m y) :
    (releaseFrame (Event.path k x) i (time m)).atSite 0 ((Event.path k y).site (time m)) (gap m) := by
  rcases m with _|(_|⟨j,b⟩)
  · contradiction
  · contradiction
  cases b <;> exact q.2
#print axioms trackStable
#print axioms trackOpen
end

open Contacts Batch Finset Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3) {n i h : ℕ} (x : Ticket)

def classification (hn : 0<n) (hi : i<44) (M : Fin n → Mode i) :
    Incoming k n i x (fun a => track k x i (M a)) := by
  let U := univ.filter (fun a => M a=none)
  let C := univ.filter (fun a => M a=some none)
  have free (a : Fin n) (z : a ∉ U ∪ C) : M a≠none ∧ M a≠some none := by
    simpa [U,C] using z
  refine ⟨U,C,fun a => time (M a),fun a => gap (M a),⟨0,hn⟩,?_,
    fun a => trackOpen k x i hi (M a),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [disjoint_left]
    intro a f g
    have c := (mem_filter.mp f).2
    have u := (mem_filter.mp g).2
    simp_all
  · intro a ha
    rw [(mem_filter.mp ha).2]
    rfl
  · intro a ha y q
    rw [(mem_filter.mp ha).2] at q
    exact q.1 _ le_rfl
  · intro a ha t l _
    rw [(mem_filter.mp ha).2]
    exact trackStable k x i hi (some none) l
  · intro a ha
    obtain ⟨p,r,l,d⟩ := trackValid i (M a) (free a ha).1 (free a ha).2
    exact ⟨p,Nat.le_succ_of_le r,l,d⟩
  · intro a ha
    exact trackSite k x i (M a) (free a ha).1 (free a ha).2
  · intro a ha eq
    have r := (trackValid i (M a) (free a ha).1 (free a ha).2).2.1
    omega
  intro a ha t lo _
  exact trackStable k x i hi _ lo

theorem completeCoverage (a : Bucket n) (e : deepAt i k n a x) :
    ∃ M : Fin n → Mode i, history (fun z => track k x i (M z)) a := by
  choose M hit using trackExists k x i a e
  exact ⟨M,hit⟩

def stage (hn : 0<n) (hi : i<44) (hh : h≤11) :=
  Load.unitCap k * avg (fun y => ∑ M : Fin n → Mode i, (classification k y hn hi M).bill hh)

theorem completeStage (hn : 0<n) (hi : i<44) (hh : h≤11) (last : i+h≤44) :
    occurrenceCost (whole i h) k n ≤ stage k hn hi hh := by
  rw [targetCost,stage]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro y
  apply bucketUnion _ univ (fun M b => whole i h k n b y ∧
    history (fun z => track k y i (M z)) b)
  · intro b e
    obtain ⟨M,u⟩ := completeCoverage k y b e.1
    exact ⟨M,mem_univ _,e,u⟩
  exact fun M _ => (classification k y hn hi M).complete hh last

theorem deepStage (hn : 0<n) (hi : i<44) (hh : h≤11) (last : i+h≤44) :
    occurrenceCost (deepAt i) k n ≤ stage k hn hi hh + occurrenceCost (partialAt i h) k n := by
  rw [partition k n i h]
  exact add_le_add (completeStage k hn hi hh last) le_rfl
#print axioms completeStage
#print axioms deepStage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
