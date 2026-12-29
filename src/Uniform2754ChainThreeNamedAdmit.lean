import Uniform2754CompleteIdleBins
import Uniform2754ChainThreeNamedLocal

/-!
New module (no old counterpart). Step (V) of `docs/reduction/ThreeGridNamedAccounts.md`,
section "From the local lemma to the opening fold", items 1 and 2: the admission bound of
`Idle.admit` with the named labels paid on first use.

For a set `Nm` of named labels and opening prices `Rf i p`, `Named.debit` charges a named label
`|S i|` at lane none and `Rf i p` at lane `p`, and every other label `Idle.debit` as before.
`Named.charge` is `Idle.charge` with this debit. `Named.admit` proves the bound of `Idle.admit`
with `Named.charge`:
* item 1: `renewBound` enlarges only the fresh active labels outside `Nm`;
* item 2: one `paidUsing`, whose per-label inputs come from `firstUseLocal` for `i ∈ Nm`
  (support `S i`, certificate at the archive's opening lane) and from `firstTail` at the
  label's own account otherwise (the receipt of `admitted`, one label at a time).
The per-label identity `debitEq` recombines the density factor with the reserve exactly as
`expandTotal` and `totalEq` do.

Hypotheses: those of `Idle.admit`, and for `i ∈ Nm` a cold account and a certificate
`FirstUse (goal B t) (S i) s (earliest s p) (Rf i p)` at the opening lane `p` of the admitted
archive when `p ≠ none`. They are jointly satisfiable: `Idle.admit`'s hypotheses hold for every
admitted archive of the chain (with `Nm = ∅` this is `Idle.admit`), named labels start fresh,
hence cold, and `FirstUse` holds with `Rf i p = (S i).card * 2^44` (`Coins.firstUse_card`).
The exclusion of lane A is not used here; it enters where the prices `Rf` are chosen.
-/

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
variable {n B s : ℕ}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {g : ℕ} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {u : Archive n} {x : Fin n → Seed}

open Coins.Density
local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _

namespace Named

/-- The opening debit with named labels: `|S i|` at lane none and `Rf i p` at lane `p` for
`i ∈ Nm`, `Idle.debit` otherwise (Named accounts, "A local lemma", the price `f`). -/
def debit (Nm : Finset (Fin n)) (Rf : Fin n → Lane → ℚ) (d : Fin n → ℚ)
    (S : Fin n → Finset Seed) (c : Fin n → Account) (s : ℕ) (i : Fin n) (l : Lane) : ℚ :=
  if i∈Nm then (if l = .none then ((S i).card:ℚ) else Rf i l)
  else Idle.debit (S i).card (c i) s l (d i)

/-- `Idle.charge` with the named debit. -/
def charge (Nm : Finset (Fin n)) (Rf : Fin n → Lane → ℚ) (d : Fin n → ℚ)
    (S : Fin n → Finset Seed) (c : Fin n → Account) (s g : ℕ) (bs : List ℕ)
    (T K : Finset (Fin n)) (E : ℕ → ℕ → ℚ) (u : Archive n) : ℚ :=
  if K⊆T then
    (∏ i,debit Nm Rf d S c s i (u.initial g bs T K i)) *
      (∏ i,traceRate g u.masks u.tracks (terminalLane T K) i bs u.rows) * E K.card (T.card-K.card)
  else 0

/-- Per-label recombination (as `expandTotal` and `totalEq`): the density factor of the
enlarged labels times the per-label price is the named debit. -/
theorem debitEq {Nm : Finset (Fin n)} {Rf : Fin n → Lane → ℚ} {d : Fin n → ℚ}
    (l : Lanes n) (i : Fin n) :
    let c' := Idle.clear c l
    let A := Density.active c' l \ Nm
    (if i∈A then Idle.ceilingRate d l i else 1) *
      (if i∈Nm then (if l i = .none then ((S i).card:ℚ) else Rf i (l i))
       else reserve (Density.expand S A i).card (c' i) s (l i)) =
      debit Nm Rf d S c s i (l i) := by
  intro c' A
  by_cases hn : i∈Nm
  · have nA : i∉A := fun h => (mem_sdiff.mp h).2 hn
    simp only [if_neg nA,one_mul,if_pos hn,debit]
  simp only [if_neg hn,debit]
  by_cases hA : i∈A
  · have hh := (mem_filter.mp (mem_sdiff.mp hA).1).2
    have cc : c' i = c i := by simp only [c',Idle.clear,if_neg hh.1]
    have fr : c i = .ordinary .fresh := cc ▸ hh.2
    have no : Account.far (c' i) (earliest s (l i)) = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      have a := due e
      rw [hh.2] at a
      exact a
    rw [if_pos hA,Idle.ceilingRate,if_neg hh.1,Idle.debit,if_neg hh.1,Density.debit,
      if_pos ⟨hh.1,fr⟩,reserve,if_neg hh.1,price,no,if_neg (by decide),hh.2]
    rfl
  rw [if_neg hA,one_mul]
  have ex : Density.expand S A i = S i := by simp only [Density.expand,if_neg hA]
  rw [ex]
  by_cases e : l i = .none
  · simp [c',Idle.clear,Idle.debit,e,reserve,settle]
  have cc : c' i = c i := by simp only [c',Idle.clear,if_neg e]
  have nf : ¬(l i ≠ .none ∧ c i = .ordinary .fresh) := by
    intro hh
    exact hA (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh.1,cc.symm ▸ hh.2⟩,hn⟩)
  rw [cc,Idle.debit,if_neg e,Density.debit,if_neg nf]

/-- **(V) Named.admit**: `Idle.admit` with the named labels paid on first use (Named accounts,
"From the local lemma to the opening fold", items 1 and 2). -/
theorem admit {d : Fin n → ℚ} (lim : Limits s S c d) {E : ℕ → ℕ → ℚ}
    (h : B≤44) (dates : calendar s bs)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (initial : ∀ i,ready (goal B t) s (S i) (c i))
    (yes : u.admits B t s g c bs T K x)
    {Nm : Finset (Fin n)} {Rf : Fin n → Lane → ℚ}
    (cold : ∀ i∈Nm,(c i).hot = false)
    (cert : ∀ i∈Nm,u.initial g bs T K i ≠ .none →
      FirstUse (goal B t) (S i) s (earliest s (u.initial g bs T K i))
        (Rf i (u.initial g bs T K i))) :
    avg (fun A => renewCount B (u.slice B t s g S c bs) T K (switchRanks T v A) t) ≤
      charge Nm Rf d S c s g bs T K E u := by
  obtain ⟨eq,yes'⟩ := Idle.adapt yes
  have low : s ≤ 36 := by cases bs <;> simp only [calendar] at dates <;> omega
  have lim' := Idle.limits lim (by omega) (u.initial g bs T K)
  have okc (i) : ready (goal B t) s (S i) (Idle.clear c (u.initial g bs T K) i) := by
    unfold Idle.clear
    split
    · intro U _; trivial
    exact initial i
  have line (i) : program s (Idle.clear c (u.initial g bs T K) i)
      (u.orders g (Idle.clear c (u.initial g bs T K)) bs i) := (yes'.1 i).1
  have sl : u.slice B t s g S c bs =
      Account.restrict (goal B t) s S (u.orders g (Idle.clear c (u.initial g bs T K)) bs) := by
    unfold Archive.slice; rw [eq]
  rw [sl]
  generalize hl : u.initial g bs T K = l at lim' okc line cert yes' ⊢
  generalize hc : Idle.clear c l = c' at lim' okc line yes' ⊢
  generalize hG : u.orders g c' bs = G at line yes' ⊢
  have small : ∀ i∈Density.active c' l \ Nm,Density.bounded s (S i) (Idle.ceilingRate d l i) :=
    fun i hi => lim'.bound i (mem_filter.mp (mem_sdiff.mp hi).1).2.2
  refine le_trans (b := (∏ i∈Density.active c' l \ Nm,Idle.ceilingRate d l i) *
      avg (fun r => renewCount B (Account.restrict (goal B t) s
        (Density.expand S (Density.active c' l \ Nm)) G) T K (switchRanks T v r) t)) ?_ ?_
  · rw [← Return.avgMultiple]
    exact avgMono fun r => renewBound low line S _ _ small T K (switchRanks T v r) t
  by_cases k : K⊆T
  swap
  · simp [charge,k,zeroIfMissing k,avg]
  generalize hA : Density.active c' l \ Nm = A at small ⊢
  have Dsub (i) : Account.restrict (goal B t) s (Density.expand S A) G i ⊆ Density.expand S A i :=
    filter_subset _ _
  have rdD (i) : ∀ y∈Account.restrict (goal B t) s (Density.expand S A) G i,
      reads (play y) (goal B t) s (G i) := fun y hy => (mem_filter.mp hy).2
  have hS (i) (hi : i∉A) : Density.expand S A i = S i := by simp only [Density.expand,if_neg hi]
  have ord (i) : G i = script g i u.masks (u.tracks i) (c' i) bs u.rows := by
    rw [←hG]; rfl
  have lane (i) : l i = backward g u.masks u.tracks (terminalLane T K) bs u.rows i := by
    rw [←hl]; rfl
  let F' (i : Fin n) : ℚ :=
    if i∈Nm then (if l i = .none then ((S i).card:ℚ) else Rf i (l i))
    else reserve (Density.expand S A i).card (c' i) s (l i)
  let τ (i : Fin n) := traceRate g u.masks u.tracks (terminalLane T K) i bs u.rows
  have out (i) : FirstOut (goal B t) (Account.restrict (goal B t) s (Density.expand S A) G i)
      (terminalLane T K i) (process s (c' i) (G i)).hot (F' i * τ i) := by
    have pr : program s (c' i) (script g i u.masks (u.tracks i) (c' i) bs u.rows) :=
      ord i ▸ line i
    have rd : ∀ y∈Account.restrict (goal B t) s (Density.expand S A) G i,
        reads (play y) (goal B t) s (script g i u.masks (u.tracks i) (c' i) bs u.rows) :=
      fun y hy => ord i ▸ rdD i y hy
    rw [ord i]
    by_cases hn : i∈Nm
    · have nA : i∉A := fun e => (mem_sdiff.mp (hA ▸ e)).2 hn
      have sub : Account.restrict (goal B t) s (Density.expand S A) G i ⊆ S i := by
        intro y hy; have q := Dsub i hy; rwa [hS i nA] at q
      have cz : (c' i).hot = false := by
        rw [←hc]; unfold Idle.clear; split
        · rfl
        · exact cold i hn
      have f := firstUseLocal (w:=goal B t) (z:=terminalLane T K) (N:=(S i).card)
        (Rv:=Rf i (l i)) (card_le_card sub) dates yes'.2.2 pr rd cz
        (fun hp => by
          rw [←lane i] at hp ⊢
          exact (cert i hn hp).restrict sub)
      rw [←lane i] at f
      simpa only [F',if_pos hn] using f
    · have rdy : ready (goal B t) s (Account.restrict (goal B t) s (Density.expand S A) G i) (c' i) := by
        intro U su
        by_cases hi : i∈A
        · have fr : c' i = .ordinary .fresh := (mem_filter.mp (mem_sdiff.mp (hA ▸ hi)).1).2.2
          rw [fr]; trivial
        · exact okc i U (su.trans (fun y hy => by have q := Dsub i hy; rwa [hS i hi] at q))
      have f := firstTail (w:=goal B t) (d:=c' i) (N:=(Density.expand S A i).card)
        (M:=reserve (Density.expand S A i).card (c' i) s (l i))
        (card_le_card (Dsub i)) dates yes'.2.2 pr rd rfl rdy low (by rw [lane i])
      simpa only [F',if_neg hn] using f
  have key (i : ↥T) : i.val∈K ↔ (process s (c' i.val) (G i.val)).hot = true := by
    have st : (process s (c' i.val) (G i.val)).hot = live (play (x i.val)) (goal B t) 36 := by
      rw [←hG]; exact (yes'.1 i.val).2.2
    rw [st]; exact yes'.2.1 i.val
  have paid := paidUsing (B:=B) (v:=v) (t:=t)
    (S:=Account.restrict (goal B t) s (Density.expand S A) G) h k (fun i => F' i * τ i)
    (fun i => (out i).1) (fun i ni => firstOff (out i) k ni) tbl pos
    (fun i => firstPaid (out i.val) (key i))
  have nnA : 0 ≤ ∏ i∈A,Idle.ceilingRate d l i :=
    prod_nonneg fun i _ => lim'.nn i
  refine (mul_le_mul_of_nonneg_left paid nnA).trans_eq ?_
  unfold charge
  rw [if_pos k,hl,prod_mul_distrib,←mul_assoc,←mul_assoc]
  congr 2
  rw [show (∏ i∈A,Idle.ceilingRate d l i) = ∏ i,if i∈A then Idle.ceilingRate d l i else 1 by
    rw [prod_ite_mem,univ_inter],←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have e := debitEq (c:=c) (S:=S) (s:=s) (Nm:=Nm) (Rf:=Rf) (d:=d) l i
  simp only [hc,hA] at e
  exact e

end Named
end Coins.Account

#print axioms Coins.Account.Named.debitEq
#print axioms Coins.Account.Named.admit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
