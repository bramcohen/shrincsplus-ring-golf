import Uniform2754OrderedGapKernels

-- Uniform2754OrderedGapPolicy
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

/-- Missing states are covered by the histogram. Present states retain
exactly the degrees strictly below their specified count. -/
abbrev Policy := ℕ → Bool → Paired.Window → Option ℕ

def chooseCost (B : ℚ) (count : Option ℕ) (cost : ℕ → ℚ) : ℚ :=
  match count with
  | none => B
  | some m => min B (max 0 (cost m))

theorem chooseCost_bounds {B : ℚ} (h : 0 ≤ B) (count : Option ℕ) (cost : ℕ → ℚ) :
    0 ≤ chooseCost B count cost ∧ chooseCost B count cost ≤ B := by
  cases count with
  | none => exact ⟨h,le_rfl⟩
  | some m => exact ⟨le_min h (le_max_left ..),min_le_left ..⟩

theorem chooseCost_payment (B : ℚ) (count : Option ℕ) (cost : ℕ → ℚ) :
    ∃ m, cost m ≤ chooseCost B count cost ∨ B ≤ chooseCost B count cost := by
  cases count with
  | none => exact ⟨0,Or.inr le_rfl⟩
  | some m =>
    refine ⟨m,?_⟩
    rcases le_total B (max 0 (cost m)) with h|h
    · exact Or.inr (le_min le_rfl h)
    exact Or.inl ((le_max_right ..).trans (le_min h le_rfl))

structure Histogram (n : ℕ) (b : Fin 11) (c : ℕ) (V : Tier → ℚ)
    (L : ℕ → ℕ → ℚ) : Prop where
  pos : ∀ a t, 0 ≤ L a t
  mono : ∀ a, Monotone (L a)
  nn : ∀ s, 0 ≤ V s
  better : ∀ s t, Tier.Below s t → V s ≤ V t
  out : ∀ t, t ≤ n → V (maxTier c t) ≤ L b.val t
  prior : ∀ a, a < b.val → ∀ t, t ≤ n → growth n (L (a+1)) t ≤ L a t

variable (n u : ℕ) (b : Fin 11) (c : ℕ) (V : Tier → ℚ) (L : ℕ → ℕ → ℚ) (P : Policy)

def fallback (n : ℕ) (L : ℕ → ℕ → ℚ) (a : ℕ) (w : Paired.Window) :=
  growth n (L a) (min n (recentCount w))

def backward : ℕ → Prices
  | 0 => fun i w => chooseCost (fallback n L b.val w) (P b.val i w)
      (fun m => terminalMix n u b c i w m V (L b.val))
  | r+1 => fun i w =>
      let a := b.val-(r+1)
      chooseCost (fallback n L a w) (P a i w)
        (fun m => fullMix n u a i w m (backward r) (L a))

def value (a : ℕ) := backward n u b c V L P (b.val-a)

theorem value_last (i : Bool) (w : Paired.Window) :
    value n u b c V L P b.val i w =
      chooseCost (fallback n L b.val w) (P b.val i w)
        (fun m => terminalMix n u b c i w m V (L b.val)) := by
  rw [value,Nat.sub_self,backward]

theorem value_step {a : ℕ} (h : a < b.val) (i : Bool) (w : Paired.Window) :
    value n u b c V L P a i w =
      chooseCost (fallback n L a w) (P a i w)
        (fun m => fullMix n u a i w m (value n u b c V L P (a+1)) (L a)) := by
  rw [value,show b.val-a = b.val-(a+1)+1 by omega,backward]
  dsimp only
  rw [show b.val-(b.val-(a+1)+1)=a by omega]
  rfl

theorem policy_valid (h : Histogram n b c V L) :
    KernelEstimate n u b c V (value n u b c V L P) L := by
  refine ⟨h.pos,h.mono,h.nn,h.better,h.out,?_,?_,?_⟩
  · intro a ha i w
    have pos : 0 ≤ fallback n L (a+1) w := by
      unfold fallback growth
      exact sum_nonneg fun _ _ => mul_nonneg (by unfold grantMass; positivity) (h.pos ..)
    have le := h.prior a ha _ (min_le_left n (recentCount w))
    suffices ∃ f, value n u b c V L P (a+1) i w =
        chooseCost (fallback n L (a+1) w) (P (a+1) i w) f by
      obtain ⟨f,e⟩ := this
      rw [e]
      have x := chooseCost_bounds pos (P (a+1) i w) f
      exact ⟨x.1,x.2.trans le⟩
    by_cases e : a+1=b.val
    · rw [e,value_last];exact ⟨_,rfl⟩
    rw [value_step _ _ _ _ _ _ _ (by omega : a+1<b.val)]
    exact ⟨_,rfl⟩
  · intro i w hw
    rw [value_last,fallback,min_eq_right hw]
    exact chooseCost_payment _ _ _
  intro a ha i w hw
  rw [value_step _ _ _ _ _ _ _ ha,fallback,min_eq_right hw]
  exact chooseCost_payment _ _ _

#print axioms policy_valid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single

-- Uniform2754OrderedGapForward
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

theorem growth_nn {D : ℕ → ℚ} (pos : ∀ t, 0 ≤ D t) (n t : ℕ) :
    0 ≤ growth n D t := by
  unfold growth
  exact sum_nonneg fun _ _ => mul_nonneg (by unfold grantMass; positivity) (pos _)

def growFrom (n c : ℕ) (V : Tier → ℚ) : ℕ → ℕ → ℚ
  | 0 => fun t => V (maxTier c (min n t))
  | r+1 => growth n (growFrom n c V r)

def hist (n : ℕ) (b : Fin 11) (c : ℕ) (V : Tier → ℚ) (a : ℕ) :=
  growFrom n c V (b.val-a)

theorem hist_step (n : ℕ) (b : Fin 11) (c : ℕ) (V : Tier → ℚ) {a : ℕ} (ha : a < b.val) :
    hist n b c V a = growth n (hist n b c V (a+1)) := by
  rw [hist,show b.val-a=b.val-(a+1)+1 by omega,growFrom,hist]

structure Tariff (V : Tier → ℚ) : Prop where
  nn : ∀ s, 0 ≤ V s
  mono : ∀ s t, Tier.Below s t → V s ≤ V t

theorem Tariff.valid {V : Tier → ℚ} (h : Tariff V) (n : ℕ) (b : Fin 11) (c : ℕ) :
    Histogram n b c V (hist n b c V) := by
  have prop (r : ℕ) : (∀ t, 0 ≤ growFrom n c V r t) ∧ Monotone (growFrom n c V r) := by
    induction r with
    | zero =>
      rw [growFrom]
      exact ⟨fun t => h.nn _,fun _ _ e => h.mono _ _ (maxTier_mono c (min_le_min le_rfl e))⟩
    | succ r ih =>
      rw [growFrom]
      exact ⟨growth_nn ih.1 n,growth_mono n ih.2⟩
  refine ⟨fun a => (prop (b.val-a)).1,fun a => (prop (b.val-a)).2,h.nn,h.mono,?_,?_⟩
  · intro t ht
    simp only [hist,Nat.sub_self,growFrom,min_eq_right ht,le_refl]
  intro a ha t _
  rw [hist_step n b c V ha]

namespace Forward

abbrev Bill := Prices → (ℕ → ℚ) → ℚ

def root (n u : ℕ) : Bill := fun F _ => Paired.starting u n false (liftPrices F)

def dispatch (n u a : ℕ) (P : Policy) (F : Prices) (D : ℕ → ℚ) : Prices :=
  fun i w => chooseCost (growth n D (min n (recentCount w))) (P a i w)
    (fun m => fullMix n u a i w m F D)

def finish (n u : ℕ) (b : Fin 11) (c : ℕ) (P : Policy) (V : Tier → ℚ) : Prices :=
  let D := growFrom n c V 0
  fun i w => chooseCost (growth n D (min n (recentCount w))) (P b.val i w)
    (fun m => terminalMix n u b c i w m V D)

/-- A single forward step may be shared across every later date. -/
def Step (n u a : ℕ) (P : Policy) (X Y : Bill) :=
  ∀ (F : Prices) (D : ℕ → ℚ), (∀ t, 0 ≤ D t) → Monotone D →
    (∀ i w, 0 ≤ F i w ∧ F i w ≤ D (min n (recentCount w))) →
    X (dispatch n u a P F D) (growth n D) ≤ Y F D

def Cover (n u : ℕ) (P : Policy) (a : ℕ) (Y : Bill) :=
  ∃ X : ℕ → Bill, X 0 = root n u ∧ X a = Y ∧ ∀ j, j < a → Step n u j P (X j) (X (j+1))

theorem Cover.price {n u c : ℕ} {b : Fin 11} {V : Tier → ℚ} {P : Policy}
    {Y : Bill} (h : Cover n u P b.val Y) (v : Tariff V) :
    Paired.starting u n false (liftPrices (value n u b c V (hist n b c V) P 0)) ≤
      Y (finish n u b c P V) (growth n (growFrom n c V 0)) := by
  obtain ⟨X,x,y,step⟩ := h
  let L := hist n b c V
  let Q := value n u b c V L P
  have hl := v.valid n b c
  have hq := policy_valid n u b c V L P hl
  have bound (a : ℕ) (ha : a ≤ b.val) :
      root n u (Q 0) (growth n (L 0)) ≤ X a (Q a) (growth n (L a)) := by
    induction a with
    | zero => rw [x]
    | succ a ih =>
      have lt : a < b.val := ha
      apply (ih lt.le).trans
      have e : Q a = dispatch n u a P (Q (a+1)) (L a) := by
        funext i w
        exact value_step n u b c V L P lt i w
      rw [e]
      have t := step a lt (Q (a+1)) (L a) (hl.pos a) (hl.mono a) (hq.cap a lt)
      have r : L a = growth n (L (a+1)) := hist_step n b c V lt
      exact t.trans_eq (congrArg (X (a+1) (Q (a+1))) r)
  have e : L b.val = growFrom n c V 0 := by unfold L hist;rw [Nat.sub_self]
  have d : Q b.val = finish n u b c P V := by
    funext i w
    unfold Q
    rw [value_last,fallback,e]
    rfl
  have r := bound b.val le_rfl
  rw [y,e,d] at r
  exact r

#print axioms Cover.price
end Forward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single

-- Uniform2754OrderedGapScan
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


namespace Forest.Physical
open Paired.Forest
open Single

/-- Six steps cover the 26 readout dates. The cut choices and intermediate
bills are shared by every readout. -/
structure Scan (n u : ℕ) (P : Policy) (X : ℕ → Forward.Bill) : Prop where
  root : X 0 = Forward.root n u
  step : ∀ a, a < 6 → Forward.Step n u a P (X a) (X (a+1))

def endCharge (n u : ℕ) (b : Fin 11) (c : ℕ) (P : Policy) (X : ℕ → Forward.Bill)
    (V : Tier → ℚ) :=
  X b.val (Forward.finish n u b c P V) (Single.growth n (growFrom n c V 0))

theorem Scan.word {P : Policy} {X : ℕ → Forward.Bill}
    (scan : Scan n (Event.width k) P X) (hi : n ≤ 73)
    (b : Fin 11) (c : ℕ) (hc : c < 4) (hj : 4*b.val+c < 26)
    (V : Fin 63 → Tier → ℚ) {q : ℚ}
    (price : ∀ i ∈ kept57 n (4*b.val+c), Single.Tariff (V i))
    (menus : ∀ i ∈ kept57 n (4*b.val+c),∃ (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11),
        ∀ s,Tier.ok n s → Menu n k hj w hw (b.val+1)
          (forecast n k (4*b.val+c) s) (V i s))
    (bill : commonPrice k n * (Load.unitCap k *
        endCharge n (Event.width k) b c P X (fun s => ∑ i ∈ kept57 n (4*b.val+c), V i s)) ≤ q) :
    word57 k n (4*b.val+c) q := by
  let T := fun s => ∑ i ∈ kept57 n (4*b.val+c), V i s
  have t : Single.Tariff T := by
    exact ⟨fun s => sum_nonneg fun i h => (price i h).nn s,
      fun s r e => sum_le_sum fun i h => (price i h).mono s r e⟩
  have u : Width (Event.width k) := by unfold Width;fin_cases k <;> decide +kernel
  have v := policy_valid n (Event.width k) b c T (Single.hist n b c T) P (t.valid n b c)
  have route : Forward.Cover n (Event.width k) P b.val (X b.val) :=
    ⟨X,scan.root,rfl,fun j h => scan.step j (by omega)⟩
  refine ⟨b,c,rfl,hc,hj,V,_,fun i h => (price i h).nn,menus,v.toSplit.toWord u hi hc,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (route.price (c:=c) t) (Load.capPos k))
    (by unfold commonPrice Load.common;positivity)) bill

#print axioms Scan.word
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
