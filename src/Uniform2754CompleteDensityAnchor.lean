import Uniform2754CompleteDensityLedger
import Uniform2754ChainRepairPhysicalTight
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

open Coins.Density
local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _

def reduced (d : Fin n → ℚ) (S : Fin n → Finset Seed) (c : Fin n → Account) (s g : ℕ)
    (bs : List ℕ) (T K : Finset (Fin n)) (E : ℕ → ℕ → ℚ) (u : Archive n) :=
  Density.bill d (fun i => (S i).card) c s g u.masks u.tracks bs u.rows T K E

structure Limits (s : ℕ) (S : Fin n → Finset Seed) (c : Fin n → Account) (d : Fin n → ℚ) : Prop where
  nn : ∀ i, 0 ≤ d i
  bound : ∀ i, c i = .ordinary .fresh → Density.bounded s (S i) (d i)

theorem reducedAdmission {d : Fin n → ℚ} (lim : Limits s S c d) {E : ℕ → ℕ → ℚ}
    (h : B≤44) (dates : calendar s bs)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (initial : ∀ i,ready (goal B t) s (S i) (c i))
    (yes : u.admits B t s g c bs T K x) :
    avg (fun A => renewCount B (u.slice B t s g S c bs) T K (switchRanks T v A) t) ≤
      reduced d S c s g bs T K E u := by
  let z := u.initial g bs T K
  let A := Density.active c z
  have low : s ≤ 36 := by cases bs <;> simp only [calendar] at dates <;> omega
  have line (i) : program s (c i) (u.orders g c bs i) := (yes.1 i).1
  have small : ∀ i ∈ A, Density.bounded s (S i) (d i) :=
    fun i hi => lim.bound i (mem_filter.mp hi).2.2
  have paid := admitted (v:=v) h dates tbl pos (readyExpand initial z) yes
  have posd : 0 ≤ ∏ i ∈ A,d i := prod_nonneg (fun i _ => lim.nn i)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left paid posd).trans_eq ?_)
  · rw [← Return.avgMultiple]
    exact avgMono fun r => renewBound low line S A d small T K (switchRanks T v r) t
  unfold Archive.price ledger reduced Density.bill
  dsimp only
  split
  · rw [←mul_assoc,←mul_assoc]
    exact congrArg (fun r => r * (∏ i,traceRate g u.masks u.tracks (terminalLane T K) i bs u.rows) *
      E K.card (T.card-K.card)) (expandTotal S c s d z)
  exact mul_zero _

theorem densityAnchor {d : Fin n → ℚ} (lim : Limits s S c d) {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (initial : ∀ i,ready (goal B t) s (S i) (c i))
    (P : Ranks ↥T → Bonus n → (Fin n → Seed) → Prop)
    (event : ∀ A b x,x∈Fintype.piFinset S → P A b x →
      offered bs q f R (play ∘ shifts b x) (goal B (Coins.shift b t)) ∧
      (∀ i,(c i).hot=live (play (shifts b x i)) (goal B (Coins.shift b t)) s) ∧
      (∀ i,i∈K ↔ live (play (shifts b x i)) (goal B (Coins.shift b t)) 36=true) ∧
      terminalTrial B T K (switchRanks T v A) t b.1 x b.2)
    (g : ℕ) (M : Policies) :
    ∃ U : Finset (Archive n),
      (∀ u∈U,u.permitted bs g q f M T K R B t ∧ 0≤u.rate bs ∧
        compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i,u.initial g bs T K i=.centered ↔ (c i).hot=true)) ∧
      avg (fun A => avg (fun b => ∑ x∈Fintype.piFinset S,Contacts.Masks.ind (P A b x))) ≤
        ∑ u∈U,u.rate bs * reduced d S c s g bs T K E u := by
  let cond := fun j : Trial T => j.2.2∈Fintype.piFinset S ∧ P j.1 j.2.1 j.2.2
  let test := fun (j : Trial T) (u : Archive n) =>
    u.selected bs g q f M (terminalLane T K) R (play ∘ shifts j.2.1 j.2.2)
      (goal B (Coins.shift j.2.1 t)) ∧ u.admits B t s g c bs T K j.2.2
  have pay (j : Trial T) (k : cond j) : Pays (test j) (Archive.rate bs) := by
    obtain ⟨e,l,r,_⟩ := event j.1 j.2.1 j.2.2 k.1 k.2
    exact draw h dates hq vr e l r T g M
  obtain ⟨U,ok,meet⟩ := unite cond test _ pay
  refine ⟨U,?_,?_⟩
  · intro u hu
    obtain ⟨⟨j,_,v,w⟩,nn⟩ := ok u hu
    exact ⟨⟨j.2.1,j.2.2,v⟩,nn,w.2.2,anchor w⟩
  refine le_trans (byMean (B:=B) S U T K v t P (Archive.slice B t s g S c bs)
    (Archive.rate bs) (fun u hu => (ok u hu).2) ?_) ?_
  · intro A b x hx yes
    obtain ⟨W,faces,sum⟩ := meet (A,b,x) ⟨hx,yes⟩
    refine ⟨W,?_,sum⟩
    intro u hu
    obtain ⟨⟨inside,_,adm⟩,nn⟩ := faces u hu
    exact ⟨⟨inside,included adm hx,(event A b x hx yes).2.2.2⟩,nn⟩
  apply sum_le_sum
  intro u hu
  obtain ⟨⟨j,_,_,adm⟩,nn⟩ := ok u hu
  exact mul_le_mul_of_nonneg_left (reducedAdmission lim h dates tbl pos initial adm) nn


#print axioms densityAnchor
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
