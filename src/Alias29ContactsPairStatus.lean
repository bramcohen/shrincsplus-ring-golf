import Alias29ContactsPairSegment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
section
section
variable {X K : Type} (p : X → Path)
theorem sparseStep {key : X → K} {S T : Finset X} {d n s : ℕ} {M : ℚ}
    {r : Choice} {w : Path} {B : Type} [DecidableEq B] (f : X → B) (F : Finset B)
    (old : Sparse p key S d M) (sub : T ⊆ S)
    (models : ∀ x ∈ T, Choice.Matches (p x) w s r)
    (span : r.shape.first ≤ r.shape.finalBit) (time : d+n=s+r.shape.first) (last : s+r.shape.finalBit ≤ 44)
    (h : ∀ x ∈ T, f x ∈ F)
    (agreement : ∀ x ∈ T, ∀ y ∈ T, f x=f y →
      key x=key y ∧ read (p x) d n = read (p y) d n) :
    Sparse p blank T (s+r.shape.finalBit) (F.card*M/2^(s+r.shape.finalBit-d)) := by
  intro U u e
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add,
    show 44-(s+r.shape.finalBit)+(s+r.shape.finalBit-d)=44-d by omega]
  refine groupCount f U F (fun x hx => h x (u hx)) M _ ?_
  intro V v same
  apply old V (v.trans (u.trans sub))
  intro x hx y hy
  have hx' := u (v hx)
  have hy' := u (v hy)
  have a := agreement x hx' y hy' (same x hx y hy)
  refine ⟨a.1,?_⟩
  intro i lo hi
  by_cases pre : i < d+n
  · have q := congrFun a.2 (⟨i-d,by omega⟩ : Fin n)
    simp only [read,show d+(i-d)=i by omega] at q
    exact q
  by_cases tail : s+r.shape.finalBit ≤ i
  · exact (e x (v hx) y (v hy)).2 i tail hi
  have q := Choice.fixed (models x hx') (models y hy') (i:=i-s) (by omega) (by omega)
  rw [show s+(i-s)=i by omega] at q
  exact q

theorem priceOrigin {a w : Path} {b : Fin 11} {j : Fin 4}
    {u : ℕ} (hu : Width u) (ha : (a.site 0).val < u) (hw : (w.site 0).val < u)
    (m : Demand a w (4*b.val+j.val)) (r : Site) :
    starts u b.val ≤ j.val ∧
    ((firstFiber u (4*b.val+j.val) (w.site 0).val r.val).card : ℚ) ≤
      startRate u b.val * (2*(u-1)*2^(4*b.val+j.val) : ℕ) := by
  have d := of_decide_eq_true (startCertified hu b)
  obtain ⟨i,jj⟩ := d.2.2 j (demandReachable ha hw m)
  refine ⟨i,?_⟩
  have c := (Nat.mul_le_mul_right _ (firstCap hw r.isLt)).trans jj
  unfold startRate
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (Nat.cast_pos.mpr d.1)).mpr
  exact_mod_cast c

#print axioms sparseStep
#print axioms priceOrigin
end

variable {X : Type} (p : X → Path) {w : Path} {S T : Finset X} {M : ℚ}
  {u : ℕ} (key : X → Fin u)

theorem firstTransfer {b : Fin 11} {r : Choice} (hu : Width u) (hw : (w.site 0).val < u)
    (old : Sparse p key S 0 M) (sub : T ⊆ S)
    (start : ∀ x ∈ S, (p x).site 0 ≠ w.site 0 ∧ ((p x).site 0).val = (key x).val)
    (ne : T.Nonempty) (h : r.shape.toll=1) (models : ∀ x ∈ T, Choice.Matches (p x) w (4*b.val) r) :
    r.shape ∈ activeRuns (starts u b.val) (decide (2 ≤ r.shape.first)) ∧
    Sparse p blank T (4*b.val+r.shape.finalBit)
      (M * (startRate u b.val * ((u-1:ℕ):ℚ)) * (r.shape.atom 1).copies/16) := by
  obtain ⟨x,hx⟩ := ne
  have valid := Choice.valid (models x hx)
  have d : r.shape ≠ .dark := by intro eq;rw [eq] at h;contradiction
  have q := Run.span valid d
  let z := r.site w (4*b.val)
  let n := 4*b.val+r.shape.first
  let F := firstFiber u n (w.site 0).val z.val
  have hp : ((p x).site 0).val < u := by
    change ((p x).site 0).val < u
    rw [(start x (sub hx)).2];exact (key x).isLt
  have c := priceOrigin (b:=b) (j:=⟨r.shape.first,by omega⟩) hu hp hw
    (Choice.need (models x hx) h).1 z
  refine ⟨Run.active valid h _ c.1,?_⟩
  have m := sparseStep p (fun y => (key y,read (p y) 0 n)) F old sub models
    (by omega) (by unfold n;omega) (by omega) (by
      intro y hy
      obtain ⟨e,g⟩ := start y (sub hy)
      refine mem_filter.mpr ⟨mem_univ _,fun eq => e (Fin.ext (g.trans eq)),?_⟩
      have v := position (p y) 0 n
      rw [zero_add,g] at v
      exact v.symm.trans (congrArg Fin.val (Choice.need (models y hy) h).2))
    (fun _ _ _ _ e => Prod.mk.inj e)
  apply sparseMono p m (Finset.Subset.refl _)
  refine scale (n:=n) (d:=0) valid d (Nat.zero_add _) (sparseNonneg p old) ?_ rfl
  rw [h,pow_succ]
  refine c.2.trans (le_of_eq ?_)
  push_cast
  dsimp only [n]
  ring

theorem backTransfer {b a i : ℕ} {rad : ℕ} {mark : Bool} (ok : Available rad i mark)
    (old : Sparse p blank S (4*a+i+1) M) (sub : T ⊆ S) (hi : i < 4)
    (hb : b < 11) (past : a < b)
    (release : ∀ x ∈ S, Released (p x) w (4*a+i+1) rad)
    (same : ∀ x ∈ S, ∀ y ∈ S, (p x).site (4*a+i+1)=(p y).site (4*a+i+1))
    (ne : T.Nonempty) (h : r.shape.toll=1) (models : ∀ x ∈ T, Choice.Matches (p x) w (4*b) r) :
    Sparse p blank T (4*b+r.shape.finalBit)
      (M * (prepaid rad mark * enter (b-a) r.shape.first (premium rad mark) / 4096 : ℚ) *
        (r.shape.atom 1).copies/16) := by
  obtain ⟨x,hx⟩ := ne
  have valid := Choice.valid (models x hx)
  have d : r.shape ≠ .dark := by intro eq;rw [eq] at h;contradiction
  have q := Run.span valid d
  let n := 4*b+r.shape.first-(4*a+i+1)
  have time : 4*a+i+1+n=4*b+r.shape.first := by unfold n;omega
  let z := r.site w (4*b)
  let F := fiber ((p x).site (4*a+i+1)).val n z.val
  have m := sparseStep p (fun y => read (p y) (4*a+i+1) n) F old sub models
    (by omega) time (by omega) (by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have v := position (p y) (4*a+i+1) n
      rw [time,same y (sub hy) x (sub hx),(Choice.need (models y hy) h).2] at v
      exact v.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
  apply sparseMono p m (Finset.Subset.refl _)
  refine scale valid d time (sparseNonneg p old) ?_ rfl
  have u := (Choice.need (models x hx) h).1
  rw [← time] at u
  have c := demandPrice (release x (sub hx)) u ok hi
    (show r.shape.first < 4 by omega) (age:=b-a) (by omega)
  have k := (Nat.mul_le_mul_right 4096 (show F.card ≤ ceiling (2^n) from fiberCap ..)).trans c
  rw [h,pow_succ,div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_comm _ (2:ℚ)]
  exact_mod_cast k

#print axioms firstTransfer
#print axioms backTransfer
end

inductive Status where
  | centered
  | pending
  | released (a i : ℕ) (rad : ℕ) (mark : Bool)
deriving Repr, DecidableEq

namespace Status
def live : Status → Bool
  | centered => true
  | _ => false

def factor (u : ℕ) : Status → ℕ
  | centered => 1
  | pending => u-1
  | released _ _ rad mark => prepaid rad mark

def rate (u b i : ℕ) : Status → ℚ
  | centered => 1
  | pending => startRate u b
  | released a _ rad mark => enter (b-a) i (premium rad mark) / (4096:ℚ)

def guardRate : Status → ℚ
  | centered => 0
  | pending => 1/2048
  | released a _ rad mark => guard (11-a) (premium rad mark) / (2048:ℚ)

def after (b : ℕ) (r : Choice) (mark : Bool) (old : Status) : Status :=
  if r.shape = .dark then old else if (r.shape.atSlot 3).live then centered
  else released b (r.shape.finalBit-1) r.radius mark

theorem ratePos (g : Status) (u b i : ℕ) : 0 ≤ g.rate u b i := by
  cases g <;> simp only [rate,startRate] <;> positivity

theorem guardPos (g : Status) : 0 ≤ g.guardRate := by
  cases g <;> simp only [guardRate] <;> positivity

end Status

variable {X : Type} {u : ℕ} (p : X → Path) (key : X → Fin u)
  (w : Path) (S : Finset X) (b : ℕ) (M : ℚ)

def History (g : Status) : Prop :=
  (∀ x ∈ S, (p x).site (4*b) = w.site (4*b) ↔ g.live = true) ∧
  match g with
  | .centered => Sparse p blank S (4*b) M
  | .pending => Sparse p key S 0 (M/((u-1:ℕ):ℚ)) ∧
      ∀ x ∈ S, (p x).site 0 ≠ w.site 0 ∧ ((p x).site 0).val = (key x).val
  | .released a i rad mark => Sparse p blank S (4*a+i+1) (M/prepaid rad mark) ∧
      a < b ∧ i < 4 ∧ Available rad i mark ∧
      (∀ x ∈ S, Released (p x) w (4*a+i+1) rad) ∧
      ∀ x ∈ S, ∀ y ∈ S, (p x).site (4*a+i+1)=(p y).site (4*a+i+1)


theorem prepaidPos {r i : ℕ} {mark : Bool} (a : Available r i mark) :
    (0:ℚ)<prepaid r mark := by
  obtain ⟨k,_⟩ := a
  apply Nat.cast_pos.mpr; unfold prepaid;split <;> omega

theorem debit {g : Status} {r : Choice} {mark : Bool}
    (v : r.shape.valid) (d : r.shape ≠ .dark)
    (ok : Available r.radius (r.shape.finalBit-1) mark)
    (bound : Sparse p blank S (4*b+r.shape.finalBit) M)
    (m : ∀ x ∈ S, Choice.Matches (p x) w (4*b) r) :
    History p key w S (b+1) (M * prepaid r.radius mark) (g.after b r mark) := by
  constructor
  · intro x hx
    rw [Status.after,if_neg d]
    have h := (current w b (m x hx).1).2
    rw [←Choice.finish (m x hx)] at h
    split <;> simp_all only [Status.live,Bool.false_eq_true,iff_false,iff_true,Bool.not_eq_true]
  rw [Status.after,if_neg d]
  split_ifs
  · rename_i h
    have l := liveStop v h
    have y : r.radius=1 := by
      cases r with
      | plain t => simp [Choice.radius,show t.wide=false from l.2]
      | muted i o x => simp only [Choice.shape,Run.atSlot] at h;split at h <;> contradiction
    rw [l.1] at bound
    change Sparse p blank S (4*(b+1)) (M*prepaid r.radius mark)
    simpa [Nat.mul_add,prepaid,y] using bound
  rename_i h
  dsimp only
  have q := Run.span v d
  have z := prepaidPos ok
  have t : 4*b+(r.shape.finalBit-1)+1=4*b+r.shape.finalBit := by omega
  refine ⟨?_,by omega,by omega,ok,?_,?_⟩
  · rw [t,mul_div_cancel_right₀ _ z.ne']
    exact bound
  · rw [t]
    exact fun x hx => Choice.released (m x hx) d h
  · rw [t]
    exact fun x hx y hy => Choice.releasedSame (m x hx) (m y hy) d h

#print axioms debit
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
