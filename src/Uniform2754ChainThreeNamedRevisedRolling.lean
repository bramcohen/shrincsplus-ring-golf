import Uniform2754ChainThreeNamedRevisedCut
import Uniform2754ChainThreeNamedQuiet

/-!
New module (no old counterpart). R6a of the revised named chain: the revised named chain with
the named cut on its first step, carried from the anchor to `rolling`
(`docs/reduction/ThreeQuiet2752.md`; `docs/reduction/ThreeGridNamedAccounts.md` item 3). These
are cost accounting lemmas for the revised credit chain. This is a partial-block quote. It is
not the full `tripleRows` bound.

* `blocksEq`: `blocksOf` depends only on masks and tracks at the calendar dates (with `project`
  it moves the route of a truncated archive to the physical track).
* `firstOK ℓ`: an archive's first leg is admitted for `ℓ` of its start lane (`Colors.Admits`).
  `FirstHolds ℓ`: this on every selected admitted archive of every trial event (the quantifiers
  of `Named.Excluded`).
* `firstOfQuiet`: `Named.Quiet … (s+4)` gives `FirstHolds (namedCount Nm)`. The route of a
  selected archive is `blocksOf` of its physical track, whose head is admitted (`headAdmit`) and
  whose head source is the archive's start lane. `firstZero`: `FirstHolds` for `ℓ = 0`, with no
  premise. `cutCount cut Nm` is `namedCount Nm` when `cut` and `0` otherwise, and `firstCut`
  gives `FirstHolds (cutCount cut Nm)` from `cut = true → Quiet (s+4)`. In ThreeQuiet2752
  `cut` is `remaining j = 0`.
* `rchargeNN`; `ranchorCut`, `rtightCut`, `rmergeCut`, `rteamsCut`: `ranchor` and the revised
  `tight`/`merge`/`teams`, which keep `firstOK` on every archive they produce.
* `rrollupCut`, `rrollingCut`: the revised `rollup`/`rolling` through `revaluateCut`. The
  first step at `s` is `cutFirst` (from `Supplies Φ` at `s`, `L s = Φ.step s`), later steps are
  `rbyStep`. The price is `avg_t Σ_a opening · scale (census a) · cutTable L (ℓ a) s (census a)`.

Notes on R1 and R5. `startReady` (R1) states one direction. The converse comes from
`(h U sub).1` in ReleaseTrace. `cutFirst` (R5) uses `Supplies` only. The later steps here take
`raccepts`, which comes from `racceptsOf` (SuffixBound:300) and needs both `Supplies` and
`covers` at each date.

Hypotheses: those of `Named.rolling` at the revised operator, plus the cut premise. `excl` is
`Named.excludedOf` of `Quiet s`. `cut = true → Quiet (s+4)` is the named `near` premise, which
ThreeQuiet2752 proves for `remaining j = 0` and which is false in general otherwise. With
`cut = false` it is vacuous and the price is the R4 price (`cutZeroFirst`). They are jointly
satisfiable: with `Nm = ∅` every named premise is vacuous.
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

/-- `blocksOf` reads masks and tracks only at the calendar dates. -/
theorem blocksEq {g : ℕ} {m m' : Masks} {X Y : Tracks n} {bs : List ℕ} (us : Atlas (Fin n))
    (z : Lanes n) (same : ∀ b∈bs,m b=m' b ∧ ∀ i,X i b=Y i b) :
    blocksOf g m X z bs us = blocksOf g m' Y z bs us := by
  induction bs generalizing us with
  | nil => cases us <;> rfl
  | cons b bs ih =>
    cases us with
    | nil => rfl
    | cons y ys =>
      obtain ⟨k,l⟩ := same b List.mem_cons_self
      have tl := ih ys (fun i h => same i (List.mem_cons_of_mem _ h))
      have bk := (project (g:=g) ys z (fun i h => same i (List.mem_cons_of_mem _ h))).2.1
      simp only [blocksOf,tl,bk,k,l]

/-- The first leg of an archive's route is admitted for `ℓ` of its start lane. -/
def firstOK (ℓ : Lanes n → ℕ) (g s : ℕ) (bs : List ℕ) (T K : Finset (Fin n)) (u : Archive n) :
    Prop :=
  Colors.Admits (ℓ (u.initial g bs T K)) g s ((u.route g bs T K).headD (blankLeg n))

/-- `firstOK` on every selected admitted archive of every trial event. -/
def FirstHolds (ℓ : Lanes n → ℕ) (s B q f : ℕ) (bs : List ℕ) (g : ℕ) (M : Policies)
    (H : Fin n → Bool) (S : Tape → Fin n → Finset Seed) (C : Tape → Fin n → Account) : Prop :=
  ∀ (T K : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (j : Trial T) (u : Archive n),
    j.2.2∈Fintype.piFinset (S t) → requests s B q f bs T K H v t j.1 j.2.1 j.2.2 →
    u.selected bs g q f M (terminalLane T K) (symbols v) (play ∘ shifts j.2.1 j.2.2)
      (goal B (Coins.shift j.2.1 t)) →
    u.admits B t s g (C t) bs T K j.2.2 → firstOK ℓ g s bs T K u

/-- The cut count: the named labels in lane `B` when `cut`, else `0`. -/
def cutCount (cut : Bool) (Nm : Finset (Fin n)) (a : Lanes n) : ℕ :=
  if cut then namedCount Nm a else 0

variable {ds : List ℕ} {q f g : ℕ} {M : Policies} {H : Fin n → Bool}
    {S : Tape → Fin n → Finset Seed} {C : Tape → Fin n → Account} {Nm : Finset (Fin n)}

theorem firstZero : FirstHolds (fun _ => 0) s B q f bs g M H S C :=
  fun _ _ _ _ _ _ _ _ _ _ => Colors.admitsZero ..

/-- The head of a feasible route is admitted for the named labels of its start lane. -/
theorem headAdmitB {r v : ℕ} {a : Fin n → Contacts.Path} {w : Contacts.Path} {us : Atlas (Fin n)}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {z : Lanes n} {X : Tracks n}
    (dates : calendar s (s::ds)) (hs : s ≠ 32)
    (e : Wide.Repair.Hybrid.possible p r q v a w R (s::ds) us)
    (physical : ∀ i b,Models (a i) w b (X i b))
    (fin : ∀ i,(z i).honest (a i) w 36)
    (far : ∀ i∈Nm,¬ near (a i) w (s+4)) :
    Colors.Admits (namedCount Nm (backward r (Wide.Repair.missing a w R) X z (s::ds) us)) r s
      ((blocksOf r (Wide.Repair.missing a w R) X z (s::ds) us).headD (blankLeg n)) := by
  cases us with
  | nil => simp [Wide.Repair.Hybrid.possible] at e
  | cons y ys =>
    have k := headAdmit dates hs e physical fin Nm far
    exact k

/-- **firstOfQuiet**: quiet named labels at `s+4` admit every first leg. -/
theorem firstOfQuiet (dates : calendar s (s::ds)) (hs : s ≠ 32)
    (quiet : Named.Quiet s B q f (s::ds) g M H S C Nm (s+4)) :
    FirstHolds (namedCount Nm) s B q f (s::ds) g M H S C := by
  intro T K v t j u hx req sel adm
  obtain ⟨X,phys,gd,_,hu⟩ := id sel
  obtain ⟨_,_,key,_⟩ := id req
  have endOK (i) : (terminalLane T K i).honest (play (shifts j.2.1 j.2.2 i))
      (goal B (Coins.shift j.2.1 t)) 36 := by
    unfold Lane.honest
    rw [←key]
    unfold terminalLane
    by_cases l : i∈K <;> by_cases m : i∈T <;> simp [l,m]
  have pos := unguided (all:=s::ds) (ascending dates).1 (fun _ _ => rfl) gd
  let m := Wide.Repair.missing (play ∘ shifts j.2.1 j.2.2) (goal B (Coins.shift j.2.1 t)) (symbols v)
  have same : ∀ b∈s::ds,(truncate X m (s::ds) u.rows).masks b=m b ∧
      ∀ i,(truncate X m (s::ds) u.rows).tracks i b=X i b := fun b hb => by
    exact ⟨by simp only [truncate]; rw [if_pos hb],fun i => by simp only [truncate]; rw [if_pos hb]⟩
  have h0 := headAdmitB (Nm:=Nm) dates hs pos phys endOK
    (quiet T K v t j u hx req sel adm)
  have er : u.route g (s::ds) T K = blocksOf g m X (terminalLane T K) (s::ds) u.rows := by
    have e1 : u.route g (s::ds) T K = (truncate X m (s::ds) u.rows).route g (s::ds) T K :=
      congrArg (fun y : Archive n => y.route g (s::ds) T K) hu
    rw [e1]
    exact blocksEq u.rows (terminalLane T K) same
  have ei : u.initial g (s::ds) T K = backward g m X (terminalLane T K) (s::ds) u.rows := by
    have e1 : u.initial g (s::ds) T K = (truncate X m (s::ds) u.rows).initial g (s::ds) T K :=
      congrArg (fun y : Archive n => y.initial g (s::ds) T K) hu
    rw [e1]
    exact (project (g:=g) u.rows (terminalLane T K) same).2.1
  unfold firstOK
  rw [er,ei]
  exact h0

/-- `FirstHolds` for the cut count. -/
theorem firstCut (cut : Bool) (dates : calendar s (s::ds)) (hs : s ≠ 32)
    (quiet : cut = true → Named.Quiet s B q f (s::ds) g M H S C Nm (s+4)) :
    FirstHolds (cutCount cut Nm) s B q f (s::ds) g M H S C := by
  cases cut with
  | false => exact firstZero
  | true =>
    have k := firstOfQuiet dates hs (quiet rfl)
    exact k

namespace Named
variable {bs : List ℕ} {K T : Finset (Fin n)} {Dens : Tape → Fin n → ℚ}
    {Rf : Tape → Fin n → Lane → ℚ}

theorem rchargeNN {d : Fin n → ℚ} {S : Fin n → Finset Seed} {c : Fin n → Account}
    {Rf : Fin n → Lane → ℚ} {E : ℕ → ℕ → ℚ} {u : Archive n}
    (nn : ∀ i,0 ≤ d i) (pos : 0 ≤ E K.card (T.card-K.card)) (good : ∀ i,sound (c i))
    (rfnn : ∀ i∈Nm,∀ p,0 ≤ Rf i p) :
    0 ≤ rcharge Nm Rf d S c s g bs T K E u := by
  unfold rcharge
  split
  · exact mul_nonneg (mul_nonneg (prod_nonneg fun i _ => debitNN nn good rfnn i _)
      (prod_nonneg fun _ _ => rtraceNN)) pos
  exact le_rfl

/-- `ranchor`, keeping `firstOK` on every archive. -/
theorem ranchorCut {d : Fin n → ℚ} {S : Fin n → Finset Seed} {c : Fin n → Account}
    {t : Tape} {v : DrawRanks n} {R : Ranks (Fin n)}
    (lim : Limits s S c d) {E : ℕ → ℕ → ℚ} (h : B≤44)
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
    {Rf : Fin n → Lane → ℚ}
    (cold : ∀ i∈Nm,(c i).hot = false)
    (certs : ∀ i∈Nm,∀ p : Lane,p ≠ .none → p ≠ .a → p ≠ .centered →
      FirstUse (goal B t) (S i) s (earliest s p) (Rf i p))
    (excl : ∀ (j : Trial T) (u : Archive n),j.2.2∈Fintype.piFinset S → P j.1 j.2.1 j.2.2 →
      u.selected bs g q f M (terminalLane T K) R (play ∘ shifts j.2.1 j.2.2)
        (goal B (Coins.shift j.2.1 t)) →
      u.admits B t s g c bs T K j.2.2 → ∀ i∈Nm,u.initial g bs T K i ≠ .a)
    (ℓ : Lanes n → ℕ)
    (first : ∀ (j : Trial T) (u : Archive n),j.2.2∈Fintype.piFinset S → P j.1 j.2.1 j.2.2 →
      u.selected bs g q f M (terminalLane T K) R (play ∘ shifts j.2.1 j.2.2)
        (goal B (Coins.shift j.2.1 t)) →
      u.admits B t s g c bs T K j.2.2 → firstOK ℓ g s bs T K u) :
    ∃ U : Finset (Archive n),
      (∀ u∈U,(u.permitted bs g q f M T K R B t ∧ 0≤u.rate bs ∧
        compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i,u.initial g bs T K i=.centered ↔ (c i).hot=true)) ∧ firstOK ℓ g s bs T K u) ∧
      avg (fun A => avg (fun b => ∑ x∈Fintype.piFinset S,Contacts.Masks.ind (P A b x))) ≤
        ∑ u∈U,u.rate bs * rcharge Nm Rf d S c s g bs T K E u := by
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
    obtain ⟨⟨j,cj,v,w⟩,nn⟩ := ok u hu
    exact ⟨⟨⟨j.2.1,j.2.2,v⟩,nn,w.2.2,Account.anchor w⟩,first j u cj.1 cj.2 v w⟩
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
  exact mul_le_mul_of_nonneg_left (radmit lim h dates tbl pos initial adm cold cert) nn

/-- The revised `tight`, keeping `firstOK`. -/
theorem rtightCut {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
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
    (excl : Excluded s B q f bs g M H S C Nm)
    (ℓ : Lanes n → ℕ) (first : FirstHolds ℓ s B q f bs g M H S C) :
    ∃ U : DrawRanks n → Tape → Finset (Archive n),
      (∀ v t,∀ u∈U v t,(u.permitted bs g q f M T K (symbols v) B t ∧ 0≤u.rate bs ∧
        compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i,u.initial g bs T K i=.centered ↔ H i=true)) ∧ firstOK ℓ g s bs T K u) ∧
      wholeMean' S (fun z => Contacts.Masks.ind (qualifies s B q f bs T K H z.1 z.2.1 z.2.2)) ≤
        avg (fun v => avg (fun t => ∑ u∈U v t,u.rate bs *
          rcharge Nm (Rf t) (Dens t) (S t) (C t) s g bs T K E u)) := by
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
  choose U pass bound using fun v t => ranchorCut (lim t) h dates hq vr tbl pos (initial t)
    (requests s B q f bs T K H v t) (offer v t) g M (Rf:=Rf t)
    (fun i hi => (hot t i).trans (cold i hi)) (certs t)
    (fun j u a b c e => excl T K v t j u a b c e) ℓ
    (fun j u a b c e => first T K v t j u a b c e)
  refine ⟨U,?_,?_⟩
  · intro v t u m
    obtain ⟨p,fo⟩ := pass v t u m
    exact ⟨by simpa only [hot] using p,fo⟩
  rw [refreshed' S ok inv (qualifies s B q f bs T K H) T]
  exact avgMono fun v => avgMono fun t => bound v t

/-- The revised `merge`, keeping `firstOK`. -/
theorem rmergeCut {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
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
    (excl : Excluded s B q f bs g M H S C Nm) (rfnn : ∀ t,∀ i∈Nm,∀ p,0 ≤ Rf t i p)
    (ℓ : Lanes n → ℕ) (first : FirstHolds ℓ s B q f bs g M H S C) :
    ∃ V : Finset (Archive n),
      (∀ u∈V,permittedForm bs g q f M T K H u ∧ firstOK ℓ g s bs T K u) ∧
      wholeMean' S (fun z => Contacts.Masks.ind (qualifies s B q f bs T K H z.1 z.2.1 z.2.2)) ≤
        avg (fun t => ∑ u∈V,(u.rate bs * rcharge Nm (Rf t) (Dens t) (S t) (C t) s g bs T K E u) *
          markedRate bs u) := by
  obtain ⟨U,pass,bound⟩ := rtightCut h dates hq vr tbl pos ok inv H C initial hot lim g M cold
    certs excl ℓ first
  obtain ⟨V,cover⟩ := joinFinite U
  have forms (u) (m : u∈V) : permittedForm bs g q f M T K H u ∧ firstOK ℓ g s bs T K u := by
    obtain ⟨v,t,k⟩ := (cover u).mp m
    exact ⟨⟨⟨v,erase (pass v t u k).1.1⟩,(pass v t u k).1.2⟩,(pass v t u k).2⟩
  refine ⟨V,forms,bound.trans ?_⟩
  rw [avgSwap]
  apply avgMono
  intro t
  have low : s ≤ 36 := by cases bs <;> simp only [calendar] at dates <;> omega
  refine scored dates (fun v => U v t) V
    (fun u => u.rate bs * rcharge Nm (Rf t) (Dens t) (S t) (C t) s g bs T K E u) ?_ ?_ ?_ ?_
  · exact fun v u hu => (cover u).mpr ⟨v,t,hu⟩
  · intro u hu
    exact mul_nonneg (forms u hu).1.2.1 (rchargeNN (lim t).nn pos
      (fun i => validSound (initial t i _ (Subset.refl _)) low) (rfnn t))
  · intro u hu d hd
    obtain ⟨v,k⟩ := (forms u hu).1.1
    rw [k.1,fullMask,if_neg hd]
  exact fun v u hu => (erase (pass v t u hu).1.1).1

/-- `firstOK` on a tagged archive. -/
def taggedFirst (ℓ : Lanes n → ℕ) (g s : ℕ) (bs : List ℕ) (j : Tagged n) : Prop :=
  firstOK ℓ g s bs j.1.all j.1.live j.2

/-- The revised `teams`, keeping `firstOK`. -/
theorem rteamsCut {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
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
    (ℓ : Lanes n → ℕ) (first : FirstHolds ℓ s B q f bs g M H S C) :
    ∃ V : Finset (Tagged n),
      (∀ j∈V,admittedForm bs g q f M H j ∧ taggedFirst ℓ g s bs j) ∧
      wholeMean' S (fun z => Contacts.Masks.ind (allEvent D s B q f bs H z)) ≤
        avg (fun t => ∑ u∈V,rtag Nm (Rf t) (Dens t) (S t) (C t) s g bs E u) := by
  choose U pass le using fun i : Teams n => rmergeCut (K:=i.live) (T:=i.all)
    h dates hq vr (E:=E) (tbl i) (pos i) ok inv H C initial hot lim g M cold certs excl rfnn
    ℓ first
  refine ⟨D.sigma U,?_,?_⟩
  · rintro ⟨i,u⟩ hu
    exact pass i u (mem_sigma.mp hu).2
  refine le_trans (allTeams' D S (fun i z => qualifies s B q f bs i.all i.live H z.1 z.2.1 z.2.2)) ?_
  refine (sum_le_sum fun i _ => le i).trans ?_
  rw [←meanSpl]
  apply avgMono;intro t
  rw [sum_sigma]
  rfl

open Rolling SuffixBound Colors CarrierAccept

/-- The revised `rollup` with the named cut on the first step. -/
theorem rrollupCut {E : ℕ → ℕ → ℚ} {L : ℕ → Rolling.Step} {Φ : CarrierAccept.Supply}
    (h : B≤44) (dates : calendar s (s::ds)) (early : s ≤ 28)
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
    (excl : Excluded s B q f (s::ds) g M H S C Nm) (rfnn : ∀ t,∀ i∈Nm,∀ p,0 ≤ Rf t i p)
    (ℓ : Lanes n → ℕ) (first : FirstHolds ℓ s B q f (s::ds) g M H S C)
    (sup : Supplies (n:=n) g q f s M Φ) (hL : L s = Φ.step s)
    (atEnd : ∀ t : Teams n,t.cost E ≤ rescale (rrolled L) 36 t.final)
    (rest : rrecurring (n:=n) g q f M (rescale (n:=n) (rrolled L)) ds)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A) :
    wholeMean' S (fun z => Contacts.Masks.ind (allEvent D s B q f (s::ds) H z)) ≤
      avg (fun t => ∑ a∈A,opening Nm (Rf t) (Dens t) (S t) (C t) s a *
        ((Colors.scale (census a):ℚ) * cutTable L (ℓ a) s (census a))) := by
  obtain ⟨V,legal,bound⟩ := rteamsCut h dates hq vr D tbl pos ok inv H C initial hot lim g M
    cold certs excl rfnn ℓ first
  have e36 : s≤36 := by omega
  refine bound.trans (avgMono fun t => ?_)
  exact revaluateCut (Adm:=fun a u => Colors.Admits (ℓ a) g s u) (lim t).nn (rfnn t) dates
    (fun i => validSound (initial t i _ (Subset.refl _)) e36)
    (fun _ => mul_nonneg (Nat.cast_nonneg _) (rrolledGood L _ _)) atEnd
    (fun a U use => cutFirst (Or.inl early) sup hL ℓ a U use) rest A start V
    (fun j hj => (legal j hj).1) (fun j hj => (legal j hj).2)

/-- **rrollingCut**: the revised `rolling` with the named cut on the first step, from the
supplies at every date. -/
theorem rrollingCut {E : ℕ → ℕ → ℚ} {L : ℕ → Rolling.Step} {Φ : CarrierAccept.Supply}
    (h : B≤44) (dates : calendar s (s::ds)) (early : s ≤ 28)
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
    (quiet0 : Quiet s B q f (s::ds) g M H S C Nm s) (rfnn : ∀ t,∀ i∈Nm,∀ p,0 ≤ Rf t i p)
    (cut : Bool) (quiet4 : cut = true → Quiet s B q f (s::ds) g M H S C Nm (s+4))
    (sup : Supplies (n:=n) g q f s M Φ) (hL : L s = Φ.step s)
    (atEnd : ∀ t : Teams n,t.cost E ≤ rescale (rrolled L) 36 t.final)
    (dd : ∀ d∈ds,d ≤ 28 ∨ d = 32)
    (accept : ∀ d∈ds,raccepts (n:=n) g q f d M (L d))
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A) :
    wholeMean' S (fun z => Contacts.Masks.ind (allEvent D s B q f (s::ds) H z)) ≤
      avg (fun t => ∑ a∈A,opening Nm (Rf t) (Dens t) (S t) (C t) s a *
        ((Colors.scale (census a):ℚ) * cutTable L (cutCount cut Nm a) s (census a))) := by
  have stepL : ∀ d∈ds,∀ a,rroll (L d) (rrolled L (d+4)) a ≤ rrolled L d a := by
    intro d hd a
    have lt : d < 36 := by have := dd d hd; omega
    rw [rrolledStep L lt]
  exact rrollupCut h dates early hq vr D tbl pos ok inv H C initial hot lim g M cold certs
    (excludedOf dates quiet0) rfnn (cutCount cut Nm)
    (firstCut cut dates (by omega) quiet4) sup hL atEnd
    (rbyStep (rrolledGood L) dd accept stepL) A start

end Named
end Coins.Account

#print axioms Coins.Account.blocksEq
#print axioms Coins.Account.firstZero
#print axioms Coins.Account.headAdmitB
#print axioms Coins.Account.firstOfQuiet
#print axioms Coins.Account.firstCut
#print axioms Coins.Account.Named.rchargeNN
#print axioms Coins.Account.Named.ranchorCut
#print axioms Coins.Account.Named.rtightCut
#print axioms Coins.Account.Named.rmergeCut
#print axioms Coins.Account.Named.rteamsCut
#print axioms Coins.Account.Named.rrollupCut
#print axioms Coins.Account.Named.rrollingCut
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
