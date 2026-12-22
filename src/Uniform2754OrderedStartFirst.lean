import Uniform2754OrderedStartFeeChain
import Uniform2754CompleteFirstAdmission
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
set_option Elab.async false

namespace Coins.Account.Opening
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n B s g : ℕ} {bs : List ℕ} {K T : Finset (Fin n)}
    {v : DrawRanks n} {S : Fin n → Finset Seed} {t : Tape} {c : Fin n → Account}
    {u : Archive n} {x : Fin n → Seed} {i : Fin n}


open Coins.Density

theorem first {d age spent : ℕ} {mass : ℚ}
    (e : FirstUse.Entry play (goal B t) (S i) d age spent mass)
    (pos : 0 < d) (lo : d ≤ s) (hi : s ≤ d+3)
    (dates : calendar s bs) (yes : u.admits B t s g c bs T K x) (sub : K ⊆ T)
    (fresh : c i = .ordinary .fresh) :
    Entry (goal B t) (u.slice B t s g S c bs) T K i
      (FirstUse.charge (S i) mass d age spent s (lane u g bs T K i) * rate u g bs T K i) := by
  let D := u.slice B t s g S c bs i
  have inside : D ⊆ S i := filter_subset _ _
  have plan := (yes.1 i).1
  have real (a) (ha : a ∈ D) : reads (play a) (goal B t) s (u.orders g c bs i) :=
    (mem_filter.mp ha).2
  have key : terminalLane T K i = .centered ↔
      (process s (c i) (u.orders g c bs i)).hot = true := by
    rw [(yes.1 i).2.2,Function.comp_apply,←yes.2.1 i]
    by_cases a : i ∈ K <;> by_cases b : i ∈ T <;> simp [terminalLane,a,b]
  have finalLane : FirstUse.Final (terminalLane T K i) := by
    unfold FirstUse.Final terminalLane
    split_ifs <;> simp
  simp only [Archive.orders,acts,fresh] at plan real key
  have paid := FirstUse.admit (i:=i) e inside pos lo hi dates yes.2.2 plan real key finalLane
  exact Entry.ofTerminal sub (mul_nonneg (FirstUse.chargeNN e _ _) traceNN) paid.1 paid.2

structure Markers (B d s : ℕ) (t : Tape) (S : Fin n → Finset Seed) (c : Fin n → Account)
    (M : Finset (Fin n)) (R : Fin n → Lane → ℚ) : Prop where
  pos : 0 < d
  lo : d ≤ s
  hi : s ≤ d+3
  fresh : ∀ i ∈ M, c i = .ordinary .fresh
  entry : ∀ i ∈ M, ∃ age spent mass,
    FirstUse.Entry play (goal B t) (S i) d age spent mass ∧
    R i = FirstUse.charge (S i) mass d age spent s

theorem Markers.paid {M : Finset (Fin n)} {R : Fin n → Lane → ℚ} {d : ℕ}
    (marks : Markers B d s t S c M R)
    (density : Fin n → ℚ) (h : B ≤ 44) (dates : calendar s bs)
    (initial : ∀ i ∉ M, ready (goal B t) s (S i) (c i))
    (nn : ∀ i ∉ M, 0 ≤ density i)
    (small : ∀ i ∉ M, c i = .ordinary .fresh → Coins.Density.bounded s (S i) (density i)) :
    Covers B s t S c (openingProduct M R S c s density) bs ∧
      ∀ z, 0 ≤ openingProduct M R S c s density z := by
  have low : s ≤ 36 := by cases bs <;> simp only [calendar] at dates <;> omega
  refine ⟨mixedCovers M R density h dates initial nn small ?_, mixedNN M R density low initial nn ?_⟩
  · intro u g T K x yes sub i hi
    obtain ⟨age,spent,mass,e,eq⟩ := marks.entry i hi
    rw [eq]
    exact first e marks.pos marks.lo marks.hi dates yes sub (marks.fresh i hi)
  intro i hi l
  obtain ⟨age,spent,mass,e,eq⟩ := marks.entry i hi
  rw [eq]
  exact FirstUse.chargeNN e _ _

open Rolling Colors
variable {q f : ℕ} {S'' : Tape → Fin n → Finset Seed}
theorem markerRolling {E : ℕ → ℕ → ℚ} {T : ℕ → Table} {L : ℕ → Rolling.Step}
    (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f) (D : Finset (Teams n))
    (tbl : ∀ i : Teams n,table8 i.live.card (i.all.card-i.live.card) ≤ i.cost E)
    (pos : ∀ i : Teams n,0 ≤ i.cost E) (ok : ∀ t i,stable (S' t i))
    (inv : ∀ (b : Bonus n) t,S' (Coins.shift b t)=S' t)
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (hot : ∀ t i,(C t i).hot=H i)
    (d : ℕ) (J : Finset (Fin n)) (R : Tape → Fin n → Lane → ℚ)
    (density : Tape → Fin n → ℚ)
    (marks : ∀ t, Markers B d s t (S' t) (C t) J (R t))
    (initial : ∀ t i, i ∉ J → ready (goal B t) s (S' t i) (C t i))
    (nn : ∀ t i, i ∉ J → 0 ≤ density t i)
    (small : ∀ t i, i ∉ J → C t i = .ordinary .fresh →
      Coins.Density.bounded s (S' t i) (density t i))
    (g : ℕ) (M : Policies)
    (positive : ∀ d,good (T d)) (atEnd : ∀ t : Teams n,t.cost E ≤ rescale T 36 t.final)
    (accept : ∀ d∈bs,Colors.accepts (n:=n) g q f d M (L d))
    (step : ∀ d∈bs,∀ a,Rolling.roll (L d) (T (d+4)) a ≤ T d a)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A) :
    wholeMean' S' (fun z => Contacts.Masks.ind (allEvent D s B q f bs H z)) ≤
      avg (fun t => ∑ a∈A,openingProduct J (R t) (S' t) (C t) s (density t) a * rescale T s a) := by
  have paid (t) := (marks t).paid (density t) h dates (initial t) (nn t) (small t)
  exact feeRolling (fee:=fun t => openingProduct J (R t) (S' t) (C t) s (density t))
    h dates hq vr D tbl pos ok inv H C (fun t => (paid t).1) hot (fun t => (paid t).2)
    g M positive atEnd accept step A start

#print axioms markerRolling
#print axioms first
#print axioms Markers.paid
end Coins.Account.Opening
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
