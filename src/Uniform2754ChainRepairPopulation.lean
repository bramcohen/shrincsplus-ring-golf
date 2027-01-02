import Uniform2754ChainRepairSource
import Uniform2754ChainRepairPackets
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
theorem drawSum {P Q : Type} (W : Draw n → Finset P)
    (f : (Fin n → Tape) → P → Q) (fee : P → ℚ) (cost : Q → ℚ)
    (inj : ∀ x y a b,f x a=f y b → x=y ∧ a=b)
    (eq : ∀ x a,cost (f x a)=fee a) :
    ∃ D : Tape → Finset Q,(∀ t,∀ d ∈ D t,∃ x a,a∈W (t,x) ∧ d=f x a) ∧
    avg (fun r => ∑ p∈W r,fee p)=avg (fun t => (∑ d∈D t,cost d)/(2^46:ℚ)^n) := by
  let _ : DecidableEq Q := Classical.typeDecidableEq _
  let pack := fun e : Σ _ : Fin n → Tape, P => f e.1 e.2
  have h : Function.Injective pack := by
    rintro ⟨x,a⟩ ⟨y,b⟩ p
    obtain ⟨rfl,rfl⟩ := inj x y a b p
    rfl
  refine ⟨fun t => (univ.sigma (fun x => W (t,x))).image pack,?_,?_⟩
  · intro t d m
    obtain ⟨⟨x,a⟩,p,rfl⟩ := mem_image.mp m
    exact ⟨x,a,(mem_sigma.mp p).2,rfl⟩
  unfold avg Draw
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_comm (Fintype.card Tape:ℚ),
    ←div_div,←Finset.sum_div]
  simp only [sum_image h.injOn, sum_sigma, pack, eq,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins

theorem encode {q z : ℕ} {U : Finset (Fin n)} {W : Finset (Plan.Key n)}
    {v : DrawRanks n} {r : Draw n}
    (l : B=28 ∨ B=32)
    (good : ∀ e∈W, Plan.realizedRow q z B k U v e ∧ score U e.2.1 r=1)
    (uniq : Set.InjOn (roster B r) (W : Set (Plan.Key n))) :
    ∃ D : Finset (Packet n),(∀ p∈D,p.admissible q z B U v r) ∧
      (∑ e∈W,Plan.ticketFee q z B U e) = ∑ p∈D,p.fee q z B := by
  let _ : DecidableEq (Packet n) := Classical.typeDecidableEq _
  choose f ok eq cost using fun e : ↥W => issue l (good e e.property).1 (good e e.property).2
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    exact uniq i.property j.property ((eq i).symm.trans
      ((congrArg (fun p : Packet n => p.projection B U) e).trans (eq j)))
  refine ⟨W.attach.image f,?_,?_⟩
  · intro p h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ok i
  rw [sum_image inj.injOn,←sum_attach]
  exact sum_congr rfl fun i _ => (cost i).symm

def estimate (q z n B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ W : DrawRanks n → Draw n → Finset (Packet n),
    (∀ v r,∀ p∈W v r,p.admissible q z B U v r) →
    avg (fun v => avg (fun r => ∑ p∈W v r,p.fee q z B)) ≤ C U.card * U.card.factorial

theorem packetCeiling {q z : ℕ} {C : ℕ → ℚ} (l : B=28 ∨ B=32) (h : estimate q z n B C) :
    Plan.repairedCeiling q z n k B C := by
  apply reduces l
  intro U W good uniq
  choose P paid eq using fun v r => encode l (good v r) (uniq v r)
  simp_rw [eq]
  exact h U P paid
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
structure Roles (n : ℕ) where
  ys : OrderedOffers n
  A : Finset (Fin n)
  D : Finset (Fin n)
  T : Finset (Fin n)

namespace Roles
variable (c : Roles n)

def support := c.T ∪ (c.D ∪ marksOf c.ys.2) ∪ (c.A ∪ marksOf c.ys.1)
def fee (q z B : ℕ) :=
  (if B=28 then Wide.Repair.quote 28 q z c.A.card c.ys.1 else 1) *
    Wide.Repair.quote 32 q z c.D.card c.ys.2

structure Tests (q z B : ℕ) (v : DrawRanks n) (w : Contacts.Path) (a : Fin n → Contacts.Path) : Prop where
  first : if B=28 then block q z 28 v a w c.A c.ys.1 ∧ central a w 32 c.A=central a w 32 c.D
    else c.A=∅ ∧ c.ys.1=[]
  second : block q z 32 v a w c.D c.ys.2
  next : central a w 36 c.D=central a w 36 c.T
  finish : ∃ L f,Finish w a v c.T L f
end Roles

def pool (B : ℕ) (U : Finset (Fin n)) (i : Fin n) : Finset Seed :=
  if i∈U then univ else univ.filter fun s => s.1=backward s.2 B (siteAt 0)

def goal (B : ℕ) (t : Tape) := through t (backward t B (siteAt 0))
abbrev Trial (n : ℕ) := Roles n × (Fin n → Seed)

def packTrial (x : Fin n → Tape) (p : Packet n) : Trial n :=
    (⟨p.ys,p.A,p.D,p.T⟩,fun i => (p.site i,x i))

theorem trialInj (x y : Fin n → Tape) (a b : Packet n) (h : packTrial x a = packTrial y b) :
    x=y ∧ a=b := by
  obtain ⟨u,v⟩ := Prod.mk.inj h
  have z := congrArg (fun f : Fin n → Seed => fun i => (f i).2) v
  have w := congrArg (fun f : Fin n → Seed => fun i => (f i).1) v
  refine ⟨z,?_⟩
  cases a; cases b
  simp only [Roles.mk.injEq] at u
  obtain ⟨rfl,rfl,rfl,rfl⟩ := u
  exact congrArg (Packet.mk _ _ _ _) w

def acceptable (q z B : ℕ) (U : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (d : Trial n) :=
  d.1.support=U ∧ d.2 ∈ Fintype.piFinset (pool B U) ∧ d.1.Tests q z B v (goal B t) (play ∘ d.2)

theorem inPool {Y : Type} [Fintype Y] {u : Y} {P : Prop} [Decidable P] {f : Y → Prop} [DecidablePred f]
    (h : ¬P → f u) : u ∈ (if P then univ else univ.filter f) := by
  split
  · exact mem_univ _
  · exact mem_filter.mpr ⟨mem_univ _,h (by assumption)⟩

theorem acceptable_pack {q z : ℕ} {U : Finset (Fin n)} {v : DrawRanks n} {t : Tape}
    {x : Fin n → Tape} {p : Packet n} (h : p.admissible q z B U v (t,x)) :
    acceptable q z B U v t (packTrial x p) := by
  refine ⟨h.paid.symm,Fintype.mem_piFinset.mpr ?_,h.first,h.second,h.next,h.finish⟩
  intro i
  unfold pool
  exact inPool (u:=(packTrial x p).2 i) (fun hi => h.outside i hi)
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
