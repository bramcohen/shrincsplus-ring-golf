import Uniform2754CompleteFirstAction
import Uniform2754ChainRepairPhysicalLedger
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

namespace Coins.Account.FirstUse
open PhysicalRanks Paired Wide.Repair.Hybrid

variable {bs : List ℕ} {us : Atlas (Fin n)} {m : Masks} {g : ℕ} {X : Tracks n}
    {z : Lanes n} {i : Fin n} {D S : Finset Seed} {c d : Account} {xs : List Act}
    {M N : ℚ} {p : Lane}

/-- Changing only the prepaid mass leaves every subsequent choice intact. -/
structure Same (c d : Account) : Prop where
  key : c.hot = d.hot
  farAt : ∀ k, distant k c ↔ distant k d

theorem doneSame (s : ℕ) (r : Run) (M N : ℚ) :
    Same (.ordinary (Credit.done s r M)) (.ordinary (Credit.done s r N)) := by
  unfold Credit.done
  split <;> exact ⟨rfl,fun _ => Iff.rfl⟩

theorem Same.next (h : Same c d) (s : ℕ) (a : Act) :
    Same (a.target s c) (a.target s d) := by
  cases a with
  | idle => exact h
  | ticket => exact ⟨rfl,fun _ => Iff.rfl⟩
  | direct => exact doneSame ..

theorem Same.plan (h : Same c d) (a : program s c xs) :
    program s d xs ∧ (process s c xs).hot=(process s d xs).hot := by
  induction xs generalizing s c d with
  | nil => exact ⟨a,h.key⟩
  | cons x xs ih =>
    rw [program] at a ⊢
    have e := ih (h.next s x) a.2.2
    refine ⟨⟨a.1,?_,e.1⟩,e.2⟩
    have f := a.2.1
    cases x <;> simpa only [Act.allowed,h.key,h.farAt] using f

theorem Same.scriptEq (h : Same c d) (R : ℕ → Run) :
    script g i m R c bs us = script g i m R d bs us := by
  induction bs generalizing c d us with
  | nil => simp [script]
  | cons b bs ih =>
    cases us with
    | nil => simp [script]
    | cons u us =>
      have eq (k) : far c k = far d k := by simp only [far,h.farAt]
      have q (vs) : choose b c (R b) vs = choose b d (R b) vs := by
        cases vs <;> simp [choose,eq]
      rw [script,script]
      rw [q,ih (h.next _ _)]

def Result (w : Contacts.Path) (D : Finset Seed) (p : Lane) (N : ℚ) :=
  (p=.none → (D.card:ℚ) ≤ N) ∧
  (∀ U ⊆ D,∀ f : Status, f=.pending ∨ f=.centered → (f.live=true ↔ p=.centered) →
    (∀ x∈U,(play x).site 36=w.site 36 ↔ f.live=true) → p≠.none →
    ∃ W, Flex.Input play w U f W ∧ W (!f.live) ≤ N)

theorem Result.weaken (h : Result w D p M) (a : M ≤ N) : Result w D p N := by
  refine ⟨fun q => (h.1 q).trans a,?_⟩
  intro U sub f plain key eq on
  obtain ⟨W,x,y⟩ := h.2 U sub f plain key eq on
  exact ⟨W,x,y.trans a⟩

def Final (p : Lane) := p=.centered ∨ p=.b ∨ p=.none

theorem finish (f : Final p) (a : ready w 36 D c)
    (key : p=.centered ↔ c.hot=true) : Result w D p (reserve D.card c 36 p) := by
  constructor
  · intro e
    rw [e,reserve,if_pos rfl,settle,if_neg (by decide : ¬ false=true)]
    split
    · exact le_rfl
    next ne => exact unused (a D (Subset.refl _)) (fun h => (ne h).elim)
  intro U sub g plain hot hit active
  have eq : g.live=c.hot := Bool.eq_iff_iff.mpr (hot.trans key)
  have val : earliest 36 p = 36 := by
    rcases f with rfl|rfl|rfl <;> rfl
  rw [reserve,if_neg active,val]
  exact discount (a U sub) g plain hit eq

theorem resume (h : Same c d) (a : ready w s D d)
    (dates : calendar s bs) (ok : compatible g m X z bs us)
    (plan : program s c (script g i m (X i) c bs us))
    (real : ∀ x∈D, reads (play x) w s (script g i m (X i) c bs us))
    (key : z i=.centered ↔ (process s c (script g i m (X i) c bs us)).hot=true)
    (f : Final (z i))
    (bill : reserve D.card d s (backward g m X z bs us i) ≤ M) :
    Result w D (z i) (M * traceRate g m X z i bs us) := by
  have eq := h.scriptEq (g:=g) (i:=i) (m:=m) (bs:=bs) (us:=us) (X i)
  obtain ⟨run,hot⟩ := h.plan plan
  rw [hot,eq] at key
  rw [eq] at real run
  have low : s ≤ 36 := by cases bs <;> simp only [calendar] at dates <;> omega
  have good := validSound (a D (Subset.refl _)) low
  exact (finish f (execute a run real) key).weaken
    ((telescope good dates ok run).trans (mul_le_mul_of_nonneg_right bill traceNN))

#print axioms resume

variable {t age spent b : ℕ} {l : Lane}

def charge (S : Finset Seed) (M : ℚ) (t age spent s : ℕ) (l : Lane) : ℚ :=
  if l=.none then S.card else M * tariff t age spent s l

theorem idleEnd (e : Entry play w S t age spent M) (sub : D ⊆ S)
    (win : Window s l 36 p) (f : Final p) (off : p ≠ .centered) :
    Result w D p (charge S M t age spent s l) := by
  constructor
  · intro h
    rw [charge,if_pos (win.empty.mpr h)]
    exact Nat.cast_le.mpr (card_le_card sub)
  intro U u g plain hot hit on
  have ng := mt hot.mp off
  rcases plain with rfl|rfl
  · have eq : p=.b := by unfold Final at f;tauto
    subst p
    rw [charge,if_neg (mt win.empty.mp on)]
    exact ⟨_,terminal e win (u.trans sub) (fun x hx a => ng ((hit x hx).mp a)),le_rfl⟩
  exact (ng rfl).elim

abbrev freshAcct : Account := .ordinary .fresh

theorem starts {R : Run} {vs : List Visit}
    (a : (choose b freshAcct R vs).allowed b freshAcct) :
    (view R vs).starts=false := by
  by_cases eq : R=.dark
  · subst R
    cases vs <;> simp [view]
    · rfl
    split <;> rfl
  simp only [choose,if_neg eq,Act.allowed] at a
  have x : (R.atSlot 0).central = false := a.1.symm
  simp [view,eq,x]
  split <;> rfl

theorem firstStep (e : Entry play w S t age spent M) (sub : D ⊆ S)
    (pos : 0 < t) (lo : t ≤ s) (hi : s ≤ t+3)
    {R : Run} {vs : List Visit} (stop : b+4 ≤ 36)
    (ok : (view R vs).agrees p)
    (a : (choose b freshAcct R vs).allowed b freshAcct)
    (m : ∀ x∈D,(choose b freshAcct R vs).real b (play x) w)
    (win : Window s l b ((view R vs).advances (decide (b=32)) p)) :
    ((choose b freshAcct R vs)=.idle ∧ Window s l (b+4) p ∧ oneRate b R vs p=1) ∨
    ∃ d, Same ((choose b freshAcct R vs).target b freshAcct) d ∧ ready w (b+4) D d ∧
      reserve D.card d (b+4) p ≤ charge S M t age spent s l * oneRate b R vs p := by
  have nn := mul_nonneg (sparseNonneg play e.mass) (nonneg (t:=t) (age:=age)
    (spent:=spent) (s:=s) l)
  by_cases eq : R=.dark
  · subst R
    cases vs with
    | nil =>
      have off : p ≠ .centered := fun h => Bool.false_ne_true (ok.1.mpr h)
      exact Or.inl ⟨by simp [choose],win.idle stop off,by simp [oneRate]⟩
    | cons u us =>
      simp only [choose,if_true,Act.allowed,Act.real,view,oneRate] at a m win ⊢
      have v : Window s l b (if u.now then .a else .b) := by
        split_ifs at win ⊢ <;> exact win
      have use : l ≠ .none := by
        intro h
        have := v.empty.mp h
        split at this <;> contradiction
      rw [charge,if_neg use]
      exact Or.inr ⟨.marked u (M * tariff t age spent s l),⟨rfl,fun _ => Iff.rfl⟩,
        ticket e pos lo hi v a.2.1 sub m,markAfter nn a.2.1⟩
  simp only [choose,if_neg eq,Act.allowed,Act.real,oneRate] at a m ⊢
  have x : (R.atSlot 0).central = false := a.1.symm
  have v : Window s l b .a := by
    simp only [view,if_neg eq,x,Bool.false_eq_true,if_false] at win
    split at win <;> exact win
  have live : (R.atSlot 3).live=true ↔ p=.centered := by
    have h := ok.1
    cases y : (R.atSlot 3).live <;> simpa [view,eq,x,y,Operation.finishes] using h
  have use : l ≠ .none := fun h => Lane.noConfusion (v.empty.mp h)
  rw [charge,if_neg use]
  exact Or.inr ⟨_,doneSame ..,direct e pos lo hi v x stop a.2.1 eq sub m,runAfter nn a.2.1 eq live⟩

theorem walk (e : Entry play w S t age spent M) (sub : D ⊆ S)
    (pos : 0 < t) (lo : t ≤ s) (hi : s ≤ t+3)
    (dates : calendar b bs) (ok : compatible g m X z bs us)
    (plan : program b freshAcct (script g i m (X i) freshAcct bs us))
    (real : ∀ x∈D, reads (play x) w b (script g i m (X i) freshAcct bs us))
    (key : z i=.centered ↔ (process b freshAcct (script g i m (X i) freshAcct bs us)).hot=true)
    (f : Final (z i)) (win : Window s l b (backward g m X z bs us i)) :
    Result w D (z i) (charge S M t age spent s l * traceRate g m X z i bs us) := by
  induction bs generalizing b us with
  | nil =>
    rw [calendar] at dates
    subst b
    simp only [script,process] at key
    simp only [traceRate,mul_one]
    exact idleEnd e sub win f (fun h => Bool.false_ne_true (key.mp h))
  | cons d bs ih =>
    cases us with
    | nil => simp [compatible] at ok
    | cons y ys =>
      obtain ⟨rfl,stop,next⟩ := dates
      rw [compatible] at ok
      rw [script,program] at plan
      rw [script,process] at key
      simp only [script,reads] at real
      rw [traceRate,←mul_assoc]
      have v := firstStep e sub pos lo hi stop (ok.1 i) plan.2.1
        (fun x hx => (real x hx).1) win
      rcases v with ⟨idle,tail,one⟩|⟨d,same,a,bill⟩
      · rw [one,mul_one]
        rw [idle] at plan key
        simp only [idle,Act.target] at real
        exact ih next ok.2 plan.2.2 (fun x hx => (real x hx).2) key tail
      exact resume same a next ok.2 plan.2.2 (fun x hx => (real x hx).2) key f bill

theorem admit (e : Entry play w S t age spent M) (sub : D ⊆ S)
    (pos : 0 < t) (lo : t ≤ s) (hi : s ≤ t+3)
    (dates : calendar s bs) (ok : compatible g m X z bs us)
    (plan : program s freshAcct (script g i m (X i) freshAcct bs us))
    (real : ∀ x∈D, reads (play x) w s (script g i m (X i) freshAcct bs us))
    (key : z i=.centered ↔ (process s freshAcct (script g i m (X i) freshAcct bs us)).hot=true)
    (f : Final (z i)) :
    Result w D (z i) (charge S M t age spent s (backward g m X z bs us i) *
      traceRate g m X z i bs us) := by
  apply walk e sub pos lo hi dates ok plan real key f
  apply start
  cases bs with
  | nil => exact fun h => Bool.false_ne_true (key.mp h)
  | cons b bs =>
    cases us with
    | nil => simp [compatible] at ok
    | cons u us =>
      obtain ⟨rfl,_,_⟩ := dates
      rw [script,program] at plan
      rw [backward]
      intro h
      have y := (stepLaws (ops g m X b u i) (backward g m X z bs us i) (decide (b=32))).1.mp h
      exact Bool.false_ne_true ((starts plan.2.1).symm.trans y)

theorem chargeNN (e : Entry play w S t age spent M) (s : ℕ) (l : Lane) :
    0 ≤ charge S M t age spent s l := by
  unfold charge
  split
  · exact Nat.cast_nonneg _
  exact mul_nonneg (sparseNonneg play e.mass) (nonneg l)

theorem billNN (e : Entry play w S t age spent M) :
    0 ≤ charge S M t age spent s (backward g m X z bs us i) *
      traceRate g m X z i bs us := mul_nonneg (chargeNN e _ _) traceNN

#print axioms admit
#print axioms billNN

end Coins.Account.FirstUse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
