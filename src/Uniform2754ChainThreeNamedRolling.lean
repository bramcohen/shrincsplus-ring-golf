import Uniform2754ChainThreeNamedAnchor
import Uniform2754ChainThreeNamedEvaluate

/-!
New module (no old counterpart). The end of item 3 of `docs/reduction/ThreeGridNamedAccounts.md`,
section "From the local lemma to the opening fold": "Carry this expression through
`idleRolling`". `Named.tight`, `Named.merge`, `Named.teams`, `Named.rollup` and `Named.rolling`
are `idleTight` … `idleRolling` of `CompleteIdleBins` with `Named.anchor` in place of
`idleAnchor`, `Named.evaluate` in place of `evaluateIdle`, and the named opening
`Named.opening` in the final price. The single-word operation is unchanged.

New hypotheses, carried unchanged from `Named.anchor` and `Named.evaluate`:
* `cold`: named labels start cold (`H i = false`);
* `certs`: per-tape, per-lane certificates `FirstUse (goal B t) (S t i) s (earliest s p) (Rf t i p)`
  for lanes B, C, D;
* `excl` (`Named.Excluded`): on every selected admitted archive of every trial event, no named
  label opens at lane A — the named hypothesis of the note, discharged at the chain level from the
  physical witness;
* `rfnn`: the named prices are nonnegative.
They are jointly satisfiable: with `Nm = ∅` all four are vacuous; for fresh named labels `cold`
holds and `certs`, `rfnn` hold with `Rf t i p = (S t i).card * 2^44` (`Coins.firstUse_card`).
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
open Coins.Density
local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _

namespace Named
variable {bs : List ℕ} {K T : Finset (Fin n)} {S : Tape → Fin n → Finset Seed} {q f : ℕ}
    {Dens : Tape → Fin n → ℚ} {Nm : Finset (Fin n)} {Rf : Tape → Fin n → Lane → ℚ}

/-- The lane-A exclusion of the note on every selected admitted archive of every trial event,
for every team, draw and tape. -/
def Excluded (s B q f : ℕ) (bs : List ℕ) (g : ℕ) (M : Policies) (H : Fin n → Bool)
    (S : Tape → Fin n → Finset Seed) (C : Tape → Fin n → Account) (Nm : Finset (Fin n)) : Prop :=
  ∀ (T K : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (j : Trial T) (u : Archive n),
    j.2.2∈Fintype.piFinset (S t) → requests s B q f bs T K H v t j.1 j.2.1 j.2.2 →
    u.selected bs g q f M (terminalLane T K) (symbols v) (play ∘ shifts j.2.1 j.2.2)
      (goal B (Coins.shift j.2.1 t)) →
    u.admits B t s g (C t) bs T K j.2.2 → ∀ i∈Nm,u.initial g bs T K i ≠ .a

theorem chargeNN {d : Fin n → ℚ} {S : Fin n → Finset Seed} {c : Fin n → Account} {g : ℕ}
    {Rf : Fin n → Lane → ℚ} {E : ℕ → ℕ → ℚ} {u : Archive n}
    (nn : ∀ i,0 ≤ d i) (pos : 0 ≤ E K.card (T.card-K.card)) (good : ∀ i,sound (c i))
    (rfnn : ∀ i∈Nm,∀ p,0 ≤ Rf i p) :
    0 ≤ charge Nm Rf d S c s g bs T K E u := by
  unfold charge
  split
  · exact mul_nonneg (mul_nonneg (prod_nonneg fun i _ => debitNN nn good rfnn i _)
      (prod_nonneg fun _ _ => traceNN)) pos
  exact le_rfl

/-- `idleTight` with `Named.anchor`. -/
theorem tight {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card)) (ok : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S t i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i) (lim : ∀ t, Limits s (S t) (C t) (Dens t))
    (g : ℕ) (M : Policies)
    (cold : ∀ i∈Nm,H i = false)
    (certs : ∀ t,∀ i∈Nm,∀ p : Lane,p ≠ .none → p ≠ .a → p ≠ .centered →
      FirstUse (goal B t) (S t i) s (earliest s p) (Rf t i p))
    (excl : Excluded s B q f bs g M H S C Nm) :
    ∃ U : DrawRanks n → Tape → Finset (Archive n),
      (∀ v t,∀ u∈U v t,u.permitted bs g q f M T K (symbols v) B t ∧ 0≤u.rate bs ∧
        compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i,u.initial g bs T K i=.centered ↔ H i=true)) ∧
      wholeMean' S (fun z => Contacts.Masks.ind (qualifies s B q f bs T K H z.1 z.2.1 z.2.2)) ≤
        avg (fun v => avg (fun t => ∑ u∈U v t,u.rate bs *
          charge Nm (Rf t) (Dens t) (S t) (C t) s g bs T K E u)) := by
  have offer (v : DrawRanks n) (t : Tape) (A : Ranks ↥T) (b : Bonus n) (x : Fin n → Seed)
      (_ : x∈Fintype.piFinset (S t)) (p : requests s B q f bs T K H v t A b x) :
      offered bs q f (symbols v) (play ∘ shifts b x) (goal B (Coins.shift b t)) ∧
      (∀ i,(C t i).hot=live (play (shifts b x i)) (goal B (Coins.shift b t)) s) ∧
      (∀ i,i∈K ↔ live (play (shifts b x i)) (goal B (Coins.shift b t)) 36=true) ∧
      terminalTrial B T K (switchRanks T v A) t b.1 x b.2 := by
    obtain ⟨cover,start,key,term⟩ := p
    refine ⟨?_,fun i => (hot t i).trans (start i),key,term⟩
    intro d hd j
    have stop := tiny dates d hd
    exact (cover d hd j).imp_right (preserved A b (by omega)).mp
  choose U pass bound using fun v t => anchor (lim t) h dates hq vr tbl pos (initial t)
    (requests s B q f bs T K H v t) (offer v t) g M (Rf:=Rf t)
    (fun i hi => (hot t i).trans (cold i hi)) (certs t)
    (fun j u a b c e => excl T K v t j u a b c e)
  refine ⟨U,?_,?_⟩
  · intro v t u m
    simpa only [hot] using pass v t u m
  rw [refreshed' S ok inv (qualifies s B q f bs T K H) T]
  exact avgMono fun v => avgMono fun t => bound v t

/-- `idleMerge` with `Named.tight`. -/
theorem merge {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card)) (ok : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S t i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i) (lim : ∀ t, Limits s (S t) (C t) (Dens t))
    (g : ℕ) (M : Policies)
    (cold : ∀ i∈Nm,H i = false)
    (certs : ∀ t,∀ i∈Nm,∀ p : Lane,p ≠ .none → p ≠ .a → p ≠ .centered →
      FirstUse (goal B t) (S t i) s (earliest s p) (Rf t i p))
    (excl : Excluded s B q f bs g M H S C Nm) (rfnn : ∀ t,∀ i∈Nm,∀ p,0 ≤ Rf t i p) :
    ∃ V : Finset (Archive n),
      (∀ u∈V,permittedForm bs g q f M T K H u) ∧
      wholeMean' S (fun z => Contacts.Masks.ind (qualifies s B q f bs T K H z.1 z.2.1 z.2.2)) ≤
        avg (fun t => ∑ u∈V,(u.rate bs * charge Nm (Rf t) (Dens t) (S t) (C t) s g bs T K E u) *
          markedRate bs u) := by
  obtain ⟨U,pass,bound⟩ := tight h dates hq vr tbl pos ok inv H C initial hot lim g M cold certs excl
  obtain ⟨V,cover⟩ := joinFinite U
  have forms (u) (m : u∈V) : permittedForm bs g q f M T K H u := by
    obtain ⟨v,t,k⟩ := (cover u).mp m
    exact ⟨⟨v,erase (pass v t u k).1⟩,(pass v t u k).2⟩
  refine ⟨V,forms,bound.trans ?_⟩
  rw [avgSwap]
  apply avgMono
  intro t
  have low : s ≤ 36 := by cases bs <;> simp only [calendar] at dates <;> omega
  refine scored dates (fun v => U v t) V
    (fun u => u.rate bs * charge Nm (Rf t) (Dens t) (S t) (C t) s g bs T K E u) ?_ ?_ ?_ ?_
  · exact fun v u hu => (cover u).mpr ⟨v,t,hu⟩
  · intro u hu
    exact mul_nonneg (forms u hu).2.1 (chargeNN (lim t).nn pos
      (fun i => validSound (initial t i _ (Subset.refl _)) low) (rfnn t))
  · intro u hu d hd
    obtain ⟨v,k⟩ := (forms u hu).1
    rw [k.1,fullMask,if_neg hd]
  exact fun v u hu => (erase (pass v t u hu).1).1

/-- `idleTeams` with `Named.merge`. -/
theorem teams {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f) (D : Finset (Teams n))
    (tbl : ∀ i : Teams n,table8 i.live.card (i.all.card-i.live.card) ≤ i.cost E)
    (pos : ∀ i : Teams n,0 ≤ i.cost E) (ok : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S t i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i) (lim : ∀ t, Limits s (S t) (C t) (Dens t))
    (g : ℕ) (M : Policies)
    (cold : ∀ i∈Nm,H i = false)
    (certs : ∀ t,∀ i∈Nm,∀ p : Lane,p ≠ .none → p ≠ .a → p ≠ .centered →
      FirstUse (goal B t) (S t i) s (earliest s p) (Rf t i p))
    (excl : Excluded s B q f bs g M H S C Nm) (rfnn : ∀ t,∀ i∈Nm,∀ p,0 ≤ Rf t i p) :
    ∃ V : Finset (Tagged n),
      (∀ j∈V,admittedForm bs g q f M H j) ∧
      wholeMean' S (fun z => Contacts.Masks.ind (allEvent D s B q f bs H z)) ≤
        avg (fun t => ∑ u∈V,(u.2.rate bs *
          charge Nm (Rf t) (Dens t) (S t) (C t) s g bs u.1.all u.1.live E u.2) *
          markedRate bs u.2) := by
  choose U pass le using fun i : Teams n => merge (K:=i.live) (T:=i.all)
    h dates hq vr (E:=E) (tbl i) (pos i) ok inv H C initial hot lim g M cold certs excl rfnn
  refine ⟨D.sigma U,?_,?_⟩
  · rintro ⟨i,u⟩ hu
    exact pass i u (mem_sigma.mp hu).2
  refine le_trans (allTeams' D S (fun i z => qualifies s B q f bs i.all i.live H z.1 z.2.1 z.2.2)) ?_
  refine (sum_le_sum fun i _ => le i).trans ?_
  rw [←meanSpl]
  apply avgMono;intro t
  rw [sum_sigma]

/-- `idleRollup` with `Named.evaluate`: the named opening in the final price. -/
theorem rollup {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f) (D : Finset (Teams n))
    (tbl : ∀ i : Teams n,table8 i.live.card (i.all.card-i.live.card) ≤ i.cost E)
    (pos : ∀ i : Teams n,0 ≤ i.cost E) (ok : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S t i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i) (lim : ∀ t, Limits s (S t) (C t) (Dens t))
    (g : ℕ) (M : Policies)
    (cold : ∀ i∈Nm,H i = false)
    (certs : ∀ t,∀ i∈Nm,∀ p : Lane,p ≠ .none → p ≠ .a → p ≠ .centered →
      FirstUse (goal B t) (S t i) s (earliest s p) (Rf t i p))
    (excl : Excluded s B q f bs g M H S C Nm) (rfnn : ∀ t,∀ i∈Nm,∀ p,0 ≤ Rf t i p)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A) :
    wholeMean' S (fun z => Contacts.Masks.ind (allEvent D s B q f bs H z)) ≤
      avg (fun t => ∑ a∈A,opening Nm (Rf t) (Dens t) (S t) (C t) s a * F s a) := by
  obtain ⟨V,legal,bound⟩ := teams h dates hq vr D tbl pos ok inv H C initial hot lim g M
    cold certs excl rfnn
  have early : s≤36 := by cases bs <;> simp only [calendar] at dates <;> omega
  exact bound.trans (avgMono fun t =>
    evaluate (lim t).nn (rfnn t) dates (fun i => validSound (initial t i _ (Subset.refl _)) early)
      low atEnd localFees A start V legal)

open Rolling Colors
/-- `idleRolling` with the named opening (Named accounts, item 3: "Carry this expression
through `idleRolling`"). -/
theorem rolling {E : ℕ → ℕ → ℚ} {T : ℕ → Table} {L : ℕ → Rolling.Step}
    (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f) (D : Finset (Teams n))
    (tbl : ∀ i : Teams n,table8 i.live.card (i.all.card-i.live.card) ≤ i.cost E)
    (pos : ∀ i : Teams n,0 ≤ i.cost E) (ok : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S t i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i) (lim : ∀ t, Limits s (S t) (C t) (Dens t))
    (g : ℕ) (M : Policies)
    (cold : ∀ i∈Nm,H i = false)
    (certs : ∀ t,∀ i∈Nm,∀ p : Lane,p ≠ .none → p ≠ .a → p ≠ .centered →
      FirstUse (goal B t) (S t i) s (earliest s p) (Rf t i p))
    (excl : Excluded s B q f bs g M H S C Nm) (rfnn : ∀ t,∀ i∈Nm,∀ p,0 ≤ Rf t i p)
    (nn : ∀ d,good (T d)) (atEnd : ∀ t : Teams n,t.cost E ≤ rescale T 36 t.final)
    (accept : ∀ d∈bs,Colors.accepts (n:=n) g q f d M (L d))
    (step : ∀ d∈bs,∀ a,Rolling.roll (L d) (T (d+4)) a ≤ T d a)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A) :
    wholeMean' S (fun z => Contacts.Masks.ind (allEvent D s B q f bs H z)) ≤
      avg (fun t => ∑ a∈A,opening Nm (Rf t) (Dens t) (S t) (C t) s a * rescale T s a) := by
  exact rollup h dates hq vr D tbl pos ok inv H C initial hot lim g M cold certs excl rfnn
    (fun _ => mul_nonneg (Nat.cast_nonneg _) (nn _ _)) atEnd (byStep dates nn accept step) A start

end Named
end Coins.Account

#print axioms Coins.Account.Named.chargeNN
#print axioms Coins.Account.Named.tight
#print axioms Coins.Account.Named.merge
#print axioms Coins.Account.Named.teams
#print axioms Coins.Account.Named.rollup
#print axioms Coins.Account.Named.rolling
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
