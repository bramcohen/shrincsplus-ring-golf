import Uniform2754ChainLateProofPlanCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def runStart (k : Fin 3) (x y : Ticket) (t : ℕ) :=
  ((range t).filter (fun u => ¬together k x y u)).sup Nat.succ

theorem runStart_le (k : Fin 3) (x y : Ticket) (t : ℕ) :
    runStart k x y t ≤ t := by
  apply Finset.sup_le
  intro u hu
  exact mem_range.mp (mem_filter.mp hu).1

theorem runStart_eq {y : Ticket} {t r : ℕ} (le : t ≤ r)
    (same : ∀ u, t ≤ u → u < r → together k x y u) :
    runStart k x y t = runStart k x y r := by
  unfold runStart
  have e : ((range t).filter (fun u => ¬together k x y u)) =
      ((range r).filter (fun u => ¬together k x y u)) := by
    ext u
    simp only [mem_filter,mem_range]
    exact ⟨fun h => ⟨h.1.trans_le le,h.2⟩,
      fun h => ⟨lt_of_not_ge (fun g => h.2 (same u g h.1)),h.2⟩⟩
  rw [e]

theorem runStart_injective {y : Ticket} {r s : ℕ} (hr : r ≤ j+1) (hs : s ≤ j+1)
    (er : r < j+1 → ¬together k x y r) (es : s < j+1 → ¬together k x y s)
    (eq : runStart k x y r = runStart k x y s) : r = s := by
  have step (a b : ℕ) (lt : a < b) (bad : ¬together k x y a) :
      a+1 ≤ runStart k x y b :=
    Finset.le_sup (f:=Nat.succ) (mem_filter.mpr ⟨mem_range.mpr lt,bad⟩)
  rcases lt_trichotomy r s with h|h|h
  · exact (Nat.not_succ_le_self r ((step r s h (er (h.trans_le hs))).trans
      (eq.ge.trans (runStart_le k x y r)))).elim
  · exact h
  · exact (Nat.not_succ_le_self s ((step s r h (es (h.trans_le hr))).trans
      (eq.le.trans (runStart_le k x y s)))).elim

def runKey (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (i : Fin n) :=
  runStart k x (y i) (anchor a i)

variable (k : Fin 3) (hn : 0<n) (hj : j<44) (x : Ticket)
theorem sameRun {H G : Region n} {y : Bucket n}
    (h : H ∈ regions k hn hj x) (g : G ∈ regions k hn hj x)
    (a : H y) (b : G y)
    (eq : runKey k x y (planFor k hn hj x H) = runKey k x y (planFor k hn hj x G)) :
    H = G := by
  apply sameEnds k hn hj x h g a b
  funext i
  obtain ⟨l,r,u,z⟩ := (assignedPlan k hn hj x h a).2.2 i
  obtain ⟨l',r',u',z'⟩ := (assignedPlan k hn hj x g b).2.2 i
  exact runStart_injective r r' z z'
    ((runStart_eq l u).symm.trans ((congrFun eq i).trans (runStart_eq l' u')))
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


theorem runStart_prev {y : Ticket} {t : ℕ} (pos : runStart k x y t ≠ 0) :
    ¬together k x y (runStart k x y t - 1) := by
  let T := (range t).filter (fun u => ¬together k x y u)
  have ne : T.Nonempty := by
    by_contra e
    apply pos
    change T.sup Nat.succ = 0
    rw [not_nonempty_iff_eq_empty.mp e,Finset.sup_empty]
    rfl
  have eq : runStart k x y t = (T.max' ne)+1 := by
    change T.sup Nat.succ = _
    exact le_antisymm (Finset.sup_le fun u hu => Nat.succ_le_succ (le_max' T u hu))
      (Finset.le_sup (f:=Nat.succ) (T.max'_mem ne))
  rw [eq,Nat.add_sub_cancel]
  exact (mem_filter.mp (T.max'_mem ne)).2

def possibleLog (k : Fin 3) (x y : Ticket) (j s : ℕ) : Prop :=
  (∃ t : Fin j, s = t.val+1 ∧ ∃ u, directObservation (Event.path k x) (Event.path k y) t.val u ∧
    (u = false → Event.digits x t.val ≤ Event.digits y t.val)) ∨
  (∃ t : Fin j, s = t.val+2 ∧ (Event.path k y).site (t.val+1) ≠ Sibling (Event.path k x) t.val ∧
    ∃ z, Pair ((Event.path k y).site (t.val+1)) (Alias29.step (Sibling (Event.path k x) t.val) z))

theorem logPossible {a : Schedule n j} {y : Bucket n} {i : Fin n} {s : ℕ}
    (supp : supports k x y a) (e : Logged a i s) : possibleLog k x (y i) j s := by
  cases e with
  | single t u g =>
    have h := supp t
    rw [g] at h
    exact Or.inl ⟨t,rfl,u,h⟩
  | double t p z g own =>
    have h := supp t
    rw [g] at h
    simp only [positiveAt] at h
    subst i
    exact Or.inr ⟨t,rfl,(h z).1,z,(h z).2⟩

def starts (k : Fin 3) (x y : Ticket) (j : ℕ) : Finset ℕ :=
  insert 0 ((range (j+2)).filter fun s => ¬together k x y (s-1) ∧
    (together k x y s ∨ possibleLog k x y j s))

theorem keyMem {a : Schedule n j} {y : Bucket n} (supp : supports k x y a) (i : Fin n) :
    runKey k x y a i ∈ starts k x (y i) j := by
  unfold starts runKey
  rw [mem_insert]
  by_cases z : runStart k x (y i) (anchor a i) = 0
  · exact .inl z
  have le := runStart_le k x (y i) (anchor a i)
  obtain ⟨event,_,last⟩ := anchorSpec a i
  refine .inr (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le.trans last)),
    runStart_prev z,?_⟩)
  rcases le.eq_or_lt with eq | lt
  · right
    rw [eq]
    exact logPossible supp (event.resolve_left (fun h => z (eq.trans h)))
  · left
    by_contra bad
    exact Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ)
      (mem_filter.mpr ⟨mem_range.mpr lt,bad⟩) :
      (runStart k x (y i) (anchor a i))+1 ≤ runStart k x (y i) (anchor a i))
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def admitsKey (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ)
    (key r : Fin n → ℕ) :=
  ∃ a : Schedule n j, admissibleStops k x y a r ∧ runKey k x y a = key

theorem uniqueStops {y : Bucket n} {key r s : Fin n → ℕ}
    (h : admitsKey k x y j key r) (g : admitsKey k x y j key s) : r = s := by
  obtain ⟨a,⟨_,_,ha⟩,e⟩ := h
  obtain ⟨b,⟨_,_,hb⟩,f⟩ := g
  funext i
  obtain ⟨l,u,c,d⟩ := ha i
  obtain ⟨l',u',c',d'⟩ := hb i
  exact runStart_injective u u' d d'
    ((runStart_eq l c).symm.trans ((congrFun (e.trans f.symm) i).trans (runStart_eq l' c')))

variable (k : Fin 3) (hn : 0<n) (hj : j<44) (x : Ticket)

theorem coverRun (p : Profile) (y : Bucket n) (T : Finset (Fin n → ℕ))
    (price : (Fin n → ℕ) → ℚ) (nn : ∀ a ∈ T, 0 ≤ price a)
    (contains : ∀ a ∈ routeSet k hn hj x p y, runKey k x y a ∈ T)
    (upper : ∀ key ∈ T, ∀ r, admitsKey k x y j key r →
      affordable k x y j r (price key)) :
    tally k hn hj p x y ≤ ∑ key ∈ T, price key := by
  let S := overlaps k hn hj x p y
  let f := fun H : Region n => runKey k x y (planFor k hn hj x H)
  have mem {H} (e : H ∈ S) : H ∈ regions k hn hj x ∧ H y :=
    ⟨(mem_filter.mp (mem_filter.mp e).1).1,(mem_filter.mp e).2⟩
  have inj : Set.InjOn f (↑S) := by
    intro H h G g eq
    exact sameRun k hn hj x (mem h).1 (mem g).1 (mem h).2 (mem g).2 eq
  have has {H} (m : H ∈ S) : f H ∈ T := contains _ (mem_image_of_mem _ m)
  have sub : S.image f ⊆ T := by
    intro v hv
    obtain ⟨H,m,rfl⟩ := mem_image.mp hv
    exact has m
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun a ha _ => nn a ha))
  rw [sum_image inj]
  apply sum_le_sum
  intro H m
  obtain ⟨hh,hit⟩ := mem m
  exact discount k hn hj x hh hit _ (upper _ (has m) _
    ⟨_,assignedPlan k hn hj x hh hit,rfl⟩)
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def period (r : Fin n → ℕ) (l u : ℕ) :=
  univ.filter fun i => l < r i ∧ r i ≤ u

def runProfile (j : ℕ) (r : Fin n → ℕ) (s : Finset (Fin n)) :=
  let b := j-j%4
  let w := (period r b (j+1)).card
  let X := period r (b-4) b
  let Y := period r (b-8) (b-4)
  let Z := period r (b-12) (b-8)
  packed n (w+X.card+Y.card+if j%4<2 then Z.card else 0)
    ((if w>0 then 1 else 0)+(s ∩ X).card+(s ∩ Y).card)
    (if j%4=0 then (s ∩ Z).card else 0)

variable {v : Population k n j x} {b : Bucket n}
theorem periodWindow (g : generated v b) (l u : ℕ) (hu : u ≤ j) :
    window v l u = period v.r l u := by
  obtain ⟨_,a,f,s,_,_,rfl⟩ := g
  ext i
  change i ∈ (univ.filter fun w => (s w).status = 2).filter
    (fun w => l < (s w).stopAt ∧ (s w).stopAt ≤ u) ↔
      i ∈ univ.filter (fun w => l < (s w).stopAt ∧ (s w).stopAt ≤ u)
  simp only [mem_filter,mem_univ,true_and]
  cases s i <;> simp [Exit.status,Exit.stopAt] <;> omega

theorem currentPeriod (g : generated v b) (l : ℕ) (hl : l ≤ j) :
    v.C ∪ window v l (j+1) = period v.r l (j+1) := by
  obtain ⟨_,a,f,s,_,_,rfl⟩ := g
  ext i
  rw [mem_union]
  change (i ∈ univ.filter (fun w => (s w).status = 1) ∨
    i ∈ (univ.filter fun w => (s w).status = 2).filter
      (fun w => l < (s w).stopAt ∧ (s w).stopAt ≤ j+1)) ↔
    i ∈ univ.filter (fun w => l < (s w).stopAt ∧ (s w).stopAt ≤ j+1)
  simp only [mem_filter,mem_univ,true_and]
  cases s i <;> simp [Exit.status,Exit.stopAt] <;> omega

theorem keptPeriod (g : generated v b) (l u : ℕ) (hu : u ≤ j) :
    (exactSnapshot v).keep ∩ oddGap v l u =
      (exactSnapshot v).keep ∩ period v.r l u := by
  rw [← periodWindow g l u hu]
  ext i
  simp only [mem_inter,oddGap,mem_filter]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · intro h
    have e : i ∈ extras v := (premiumSelection v).choose_spec.1 h.1
    exact ⟨h.1,h.2,(mem_filter.mp e).2⟩

theorem labelByPeriod (g : generated v b) :
    (exactSnapshot v).profile = runProfile j v.r (exactSnapshot v).keep := by
  unfold Snapshot.profile runProfile
  dsimp only
  rw [← currentPeriod g _ (Nat.sub_le j (j%4)),
    ← keptPeriod g (j-j%4-4) (j-j%4) (by omega),
    ← keptPeriod g (j-j%4-8) (j-j%4-4) (by omega),
    ← keptPeriod g (j-j%4-12) (j-j%4-8) (by omega),
    ← periodWindow g (j-j%4-4) (j-j%4) (by omega),
    ← periodWindow g (j-j%4-8) (j-j%4-4) (by omega),
    ← periodWindow g (j-j%4-12) (j-j%4-8) (by omega)]
  rfl
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def peakSet (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (s : Finset (Fin n)) :=
  (∀ i ∈ s, 1 < rawFactor k x (y i) j (r i)) ∧
  Set.InjOn (fun i => (r i-1)/4) (↑s) ∧
  ∀ i, 1 < rawFactor k x (y i) j (r i) → ∃ a ∈ s, (r a-1)/4 = (r i-1)/4 ∧
    rawFactor k x (y i) j (r i) ≤ rawFactor k x (y a) j (r a)

theorem isPeak {v : Population k n j x} {b y : Bucket n} (g : generated v b)
    (hit : history v.H y) : peakSet k x y j v.r (exactSnapshot v).keep := by
  unfold peakSet
  simp_rw [← actualFactor g hit]
  obtain ⟨sub,inj,high⟩ := (premiumSelection v).choose_spec
  refine ⟨?_,inj,?_⟩
  · intro i hi
    obtain ⟨mem,d⟩ := mem_filter.mp (sub hi)
    rw [feeAt,if_pos mem,priorFee,if_neg d]
    split <;> norm_num
  · intro i hi
    apply high
    by_cases m : i ∈ v.R
    · refine mem_filter.mpr ⟨m,?_⟩
      intro d
      simp [feeAt,m,priorFee,d] at hi
    · simp [feeAt,m] at hi

def menu (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) :=
  (Fintype.piFinset (fun i => starts k x (y i) j)).filter fun key =>
    ∃ r s, admitsKey k x y j key r ∧ peakSet k x y j r s ∧ runProfile j r s = p

variable (k : Fin 3) (hn : 0<n) (hj : j<44) (x : Ticket)
theorem included (p : Profile) (y : Bucket n) (a : Schedule n j)
    (h : a ∈ routeSet k hn hj x p y) : runKey k x y a ∈ menu k x y j p := by
  obtain ⟨H,m,rfl⟩ := mem_image.mp h
  obtain ⟨m',hy⟩ := mem_filter.mp m
  obtain ⟨mem,label⟩ := mem_filter.mp m'
  obtain ⟨b,_,g⟩ := builtFrom k hn hj x mem
  have hit : history (representative k hn hj x H).H y := by
    rw [(represents k hn hj x mem).1]
    exact hy
  have z := assignedPlan k hn hj x mem hy
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (keyMem z.1),
    _,_,⟨_,z,rfl⟩,isPeak g hit,(labelByPeriod g).symm.trans label⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
