import Uniform2754ChainThreeNamedAdmit

/-!
New module (no old counterpart). Step (V') of `docs/reduction/ThreeGridNamedAccounts.md`,
section "From the local lemma to the opening fold", item 3: `Idle.idleAnchor` with the named
admission bound `Named.admit` in place of `Idle.admit`.

The archives, their rates and the averaging are those of `idleAnchor`, unchanged (the trial
witness is kept). Each archive is charged `Named.charge`. The per-archive certificate of
`Named.admit` is discharged from per-lane certificates `certs` for lanes B, C, D:
* lane none needs no certificate;
* lane A is excluded by the hypothesis `excl` on the selected admitted archives (Named
  accounts: "Require that A is excluded on this archive"), kept as a named hypothesis to be
  discharged at the chain level from the physical witness (Changes §4);
* lane centered is excluded by the cold start (`anchor`).

Hypotheses are jointly satisfiable: those of `idleAnchor` are its own; with `Nm = ∅` the new ones
are vacuous; for named labels starting fresh `cold` holds, `certs` holds with
`Rf i p = (S i).card * 2^44` (`Coins.firstUse_card`), and `excl` is a property of the archives
selected for the trial event, required by the note.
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
variable {bs : List ℕ} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {q f : ℕ} {R : Ranks (Fin n)}

open Coins.Density
local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _

namespace Named

/-- **(V') Named.anchor**: `idleAnchor` with every archive charged `Named.charge` (Named
accounts, "From the local lemma to the opening fold", item 3). -/
theorem anchor {d : Fin n → ℚ} (lim : Limits s S c d) {E : ℕ → ℕ → ℚ} (h : B≤44)
    (dates : calendar s bs) (hq : n≤q) (vr : Wave.valid q f)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (initial : ∀ i,ready (goal B t) s (S i) (c i))
    (P : Ranks ↥T → Bonus n → (Fin n → Seed) → Prop)
    (event : ∀ A b x,x∈Fintype.piFinset S → P A b x →
      offered bs q f R (play ∘ shifts b x) (goal B (Coins.shift b t)) ∧
      (∀ i,(c i).hot=live (play (shifts b x i)) (goal B (Coins.shift b t)) s) ∧
      (∀ i,i∈K ↔ live (play (shifts b x i)) (goal B (Coins.shift b t)) 36=true) ∧
      terminalTrial B T K (switchRanks T v A) t b.1 x b.2)
    (g : ℕ) (M : Policies)
    {Nm : Finset (Fin n)} {Rf : Fin n → Lane → ℚ}
    (cold : ∀ i∈Nm,(c i).hot = false)
    (certs : ∀ i∈Nm,∀ p : Lane,p ≠ .none → p ≠ .a → p ≠ .centered →
      FirstUse (goal B t) (S i) s (earliest s p) (Rf i p))
    (excl : ∀ (j : Trial T) (u : Archive n),j.2.2∈Fintype.piFinset S → P j.1 j.2.1 j.2.2 →
      u.selected bs g q f M (terminalLane T K) R (play ∘ shifts j.2.1 j.2.2)
        (goal B (Coins.shift j.2.1 t)) →
      u.admits B t s g c bs T K j.2.2 → ∀ i∈Nm,u.initial g bs T K i ≠ .a) :
    ∃ U : Finset (Archive n),
      (∀ u∈U,u.permitted bs g q f M T K R B t ∧ 0≤u.rate bs ∧
        compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i,u.initial g bs T K i=.centered ↔ (c i).hot=true)) ∧
      avg (fun A => avg (fun b => ∑ x∈Fintype.piFinset S,Contacts.Masks.ind (P A b x))) ≤
        ∑ u∈U,u.rate bs * charge Nm Rf d S c s g bs T K E u := by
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
    exact ⟨⟨j.2.1,j.2.2,v⟩,nn,w.2.2,Account.anchor w⟩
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
  obtain ⟨⟨j,cj,sel,adm⟩,nn⟩ := ok u hu
  have cert : ∀ i∈Nm,u.initial g bs T K i ≠ .none →
      FirstUse (goal B t) (S i) s (earliest s (u.initial g bs T K i))
        (Rf i (u.initial g bs T K i)) := by
    intro i hn hp
    refine certs i hn _ hp (excl j u cj.1 cj.2 sel adm i hn) ?_
    intro e
    have hot := (Account.anchor adm i).mp e
    rw [cold i hn] at hot
    exact Bool.false_ne_true hot
  exact mul_le_mul_of_nonneg_left (admit lim h dates tbl pos initial adm cold cert) nn

end Named
end Coins.Account

#print axioms Coins.Account.Named.anchor
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
