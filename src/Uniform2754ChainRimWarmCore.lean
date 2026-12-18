import Alias29PinFlexBasic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Warm
open Finset Contacts Cover Batch Paths PhysicalRanks Paired Partial.Flex

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def age (t : ℕ) (v : Status) := oldEnough t v ∧
    ∀ a i r m, v = .released a i r m → a ≤ 7 → r ≤ 2 → 4*a+i+1+9 ≤ t

def units : Status → ℕ
  | .pending => 1
  | .centered => 0
  | .released a i r m =>
    if 4*a+i+1+11 ≤ 36 then 1 else
    if a ≤ 7 ∧ ¬(r=4 ∧ m=true) then 4 else 8

theorem rate {u t : ℕ} {v : Status} (hu : Width u) (l : 36 ≤ t) (h : t ≤ 44)
    (e : age t v) (ok : ∀ a i r m, v=.released a i r m → Available r i m) :
    startPin u 9 t v ≤ (units v:ℚ)/2048 := by
  have pos : ∀ a i r m, v=.released a i r m → 1 ≤ prepaid r m := by
    intro a i r m hv
    have := (ok a i r m hv).1
    unfold prepaid
    split <;> omega
  have prev := unitsBound hu l h e.1 pos
  cases v with
  | centered => exact prev
  | pending => exact prev
  | released a i r m =>
    by_cases w : 4*a+i+1+11 ≤ 36
    · simpa only [units,endUnits,if_pos w] using prev
    by_cases p : a ≤ 7 ∧ ¬(r=4 ∧ m=true)
    case neg => simpa only [units,endUnits,if_neg w,if_neg p] using prev
    have ht : 4*a+i+1+8 ≤ t := e.1
    have hr := (ok _ _ _ _ rfl).1
    have extra : r≤2 → 4*a+i+1+9 ≤ t := e.2 a i r m rfl p.1
    have bound : ceiling (2^(t-(4*a+i+1))) * 2048 ≤
        (4 * prepaid r m) * 2^(t-(4*a+i+1)) := by
      have := pos a i r m rfl
      apply byAge (by omega)
      · intro k
        have rr : r=4 := by omega
        have mm : m≠true := fun hm => p.2 ⟨rr,hm⟩
        simp [prepaid,rr,mm]
      all_goals omega
    have pp : 0 < (prepaid r m:ℚ) := by exact_mod_cast pos a i r m rfl
    rw [units,if_neg w,if_pos p,startPin,siteRate,div_le_iff₀ pp,div_le_iff₀ (by positivity)]
    push_cast
    have x := Nat.cast_le (α:=ℚ) |>.mpr bound
    push_cast at x
    linarith only [x]


def density (g : Status) := (units g:ℚ)/2048
def assigned (v : Status) (M : ℚ) := if v.live then M else M*density v
def basicWeight (v : Status) (M : ℚ) (b : Bool) := if b then assigned v M else M

theorem normalScale (v : Status) (M : ℚ) :
    basicWeight v M = fun e => M * basicWeight v 1 e := by
  funext e;cases e <;> simp [basicWeight,assigned,mul_ite]

theorem assignedNN (v : Status) {M : ℚ} (h : 0 ≤ M) : 0 ≤ assigned v M := by
  unfold assigned density;split <;> positivity

variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {M : ℚ}
  {v : Status} {u : ℕ} {key : X → Fin u} {n : ℕ} {a : X}

theorem full (old : Paired.History p key w U 9 M v) (nv : v.live=false) : age 44 v := by
  cases v with
  | pending => exact ⟨trivial,by simp⟩
  | centered => contradiction
  | released b i r m =>
    obtain ⟨_,hb,hi,_⟩ := old.2
    refine ⟨show 4*b+i+1+8 ≤ 44 by omega,?_⟩
    intro c j s z e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Status.released.inj e
    omega
theorem stampAge (old : Paired.History p key w U 9 M v) (nv : v.live=false) {e : Pin} (hs : stamp w e) {c : Column}
    {x : X} (hx : x ∈ U) (hit : extendedSite (p x) c e.1=e.2) :
    age (min e.1 44) v := by
  refine ⟨Flex.stampAge old nv hs hx hit,?_⟩
  cases v with
  | pending => simp
  | centered => contradiction
  | released a i rad mark =>
    obtain ⟨d,j,bj,z,lz,uz,rfl⟩ := hs
    obtain ⟨_,ha,hi,ok,k,_⟩ := old.2
    have rel := k _ hx
    have hr := ok.1
    rintro b k r m e hb hr2
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Status.released.inj e
    change 4*a+i+1+9 ≤ min (36+d.val+1+j) 44
    by_cases high : 44 ≤ 36+d.val+1+j
    · omega
    change extendedSite (p x) c (36+d.val+1+j)=target (frame w (36+d.val)) j z at hit
    rw [extendedSite,if_pos (by omega : 36+d.val+1+j≤44)] at hit
    have m : markAt (p x) w (36+d.val) j z := by
      have := size_pos j
      refine ⟨lz,by omega,?_⟩
      change (frame w (36+d.val)).atSite j ((p x).site (36+d.val+1+j)) (1024+z)
      rw [hit];exact atTarget ..
    have := (Partial.limits (i:=36+d.val) (j:=j) (x:=z)
      (rev:= !w.dir (36+d.val)) (by omega) rel m).2.1 hr2
    omega

theorem pinCap (hu : Width u) (old : Paired.History p key w U 9 M v)
    {t : ℕ} (l : 36 ≤ t) (h : t ≤ 44) (e : age t v) :
    startPin u 9 t v ≤ density v := by
  refine rate hu l h e ?_
  rintro a i r m rfl
  exact old.2.2.2.2.1

theorem endAge {x : X} {r : Run} (old : Paired.History p key w U 9 M v) (hx : x ∈ U)
    (runs : Models8 (p x) w r) (toll : r.toll=1) : age (36+r.first8) v := by
  refine ⟨Partial.endAge old hx runs toll,?_⟩
  rintro a i rad m rfl ha hr
  obtain ⟨_,l,z⟩ := Run.span8 runs.1 (by rintro rfl;contradiction)
  have d := Run.arriving8 runs.1 toll
  rw [←runs.2 _ (l.trans_le z)] at d
  have q : Demand (p x) w (36+r.first8) := Or.inl ((arrivalEq ..).mp d)
  obtain ⟨_,_,hi,_,k,_⟩ := old.2
  rw [show 36+r.first8=4*a+i+1+(36+r.first8-(4*a+i+1)) by omega] at q
  have b := (ageNarrow (k _ hx) hr q).1
  omega

def simpleRun (g : Status) (r : Run) := (if r.toll=1 then density g else 1)*bits8 r
theorem runCap {g : Status} {r : Run} (hu : Width u) (old : Paired.History p key w U 9 M g)
    (v : r.valid8) (e : r.toll=1 → age (36+r.first8) g) :
    ordinaryFee u g r ≤ simpleRun g r := by
  rw [ordinaryFee,simpleRun,bits8,←mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  split
  · rename_i t
    have z := Run.span8 v (by rintro rfl; contradiction)
    exact pinCap hu old (by omega) (by omega) (e t)
  exact le_rfl

theorem fees (hu : Width u) (hw : (w.site 0).val < u) (old : Paired.History p key w U 9 M v) {t : ℕ} (lo : 36≤t) (hi : t≤44) {T : Finset X} (sub : T ⊆ U)
    (age : ∀ x ∈ T,v.live=false → age t v)
    (bound : (T.card:ℚ) ≤ M * startPin u 9 t v) :
    (T.card:ℚ) ≤ assigned v M := by
  have m := Paired.totalHistory hu hw old
  have h := (Nat.cast_nonneg _).trans m
  cases e : v.live with
  | true =>
    rw [assigned,if_pos e]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans m
  | false =>
    rcases T.eq_empty_or_nonempty with z|⟨x,hx⟩
    · rw [z,card_empty,Nat.cast_zero];exact assignedNN v h
    rw [assigned,if_neg (by simp [e])]
    exact bound.trans (mul_le_mul_of_nonneg_left (pinCap hu old lo hi (age x hx e)) h)
theorem basic (hu : Width u) (hw : (w.site 0).val < u) (old : Paired.History p key w U 9 M v) :
    Input p w U (normalize v) (basicWeight v M) := by
  have m := Paired.totalHistory hu hw old
  have n := (Nat.cast_nonneg _).trans m
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold Flex.normalize;split <;> simp
  · intro b;cases b
    · exact n
    exact assignedNN v n
  · intro x hx;rw [normalLive];exact old.1 x hx
  · intro r hr hc
    rw [normalLive] at hc
    have z : ((pool p w U r).card:ℚ) ≤ M*ordinaryFee u v r :=
      ordinaryCount hu hw old (filter_subset _ _) hr hc (fun _ hx => (mem_filter.mp hx).2)
    rcases (pool p w U r).eq_empty_or_nonempty with empty|⟨x,hx⟩
    · rw [empty,card_empty,Nat.cast_zero]
      apply mul_nonneg (by unfold bits8; positivity)
      unfold basicWeight;split
      · exact assignedNN v n
      exact n
    obtain ⟨m1,m2⟩ := mem_filter.mp hx
    have e := endAge old m1 (w:=w) (r:=r) m2
    refine z.trans ((mul_le_mul_of_nonneg_left (runCap hu old hr e) n).trans ?_)
    by_cases l : r.toll=1
    · have g : v.live=false := by
        have a := (e l).1
        cases v <;> first | rfl | contradiction
      simp only [simpleRun,l,if_true,basicWeight,assigned,g,Bool.false_eq_true,if_false,decide_true]
      exact le_of_eq (by ring)
    simp [simpleRun,l,basicWeight,mul_comm]
  · intro y _
    change ((U.filter fun x => (p x).site 44=y).card:ℚ) ≤ assigned v M
    refine fees hu hw old (t:=44) (by decide) le_rfl (filter_subset _ _) ?_ ?_
    · intro _ _ nv
      exact full old nv
    exact sparseCount (initialPin hw old (filter_subset _ _) (readyLate old (t:=44) (by decide))
      le_rfl (y:=y) (fun _ hx => (mem_filter.mp hx).2))
  intro e he
  have l : 36≤e.1 := by obtain ⟨d,j,_,z,_,_,rfl⟩ := he; simp [letter];omega
  rw [bandBox,←sum_boole,sum_product,sum_comm]
  have h (c : Column) :
      (((U.filter fun x => extendedSite (p x) c e.1=e.2).card):ℚ) ≤ assigned v M :=
    fees hu hw old (by omega : 36 ≤ min e.1 44) (min_le_right _ _) (filter_subset _ _)
      (fun _ hx nv => stampAge old nv he (c:=c) (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      (endMark hw old (filter_subset _ _) l (c:=c) (fun _ hx _ hy =>
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  simp only [sum_boole,basicWeight,if_true]
  refine (sum_le_sum (fun c _ => h c)).trans ?_
  rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
