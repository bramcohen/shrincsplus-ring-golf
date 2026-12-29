import Uniform2754ChainThreeNamedAdmit
import Uniform2754ChainThreeReleaseTrace

/-!
New module (no old counterpart). R1 of the revised named chain: `Named.admit` at the revised
price of `Uniform2754ChainThreeReleaseTrace` (`docs/reduction/Uniform2754WorkerThreeUnitReturn.md`
§§1–2; `docs/reduction/ThreeGridNamedAccounts.md`, "A local lemma for the physical count", with
`τ` the revised trace rate). This is a partial-block quote. It is not the full `tripleRows` bound.

* Skeleton. `skel` forgets every credit amount of an account. `choose`, `far`, `distant`, `hot`
  and `Act.allowed` read only the skeleton, and the revised targets have the skeleton of the old
  ones. Hence `rscriptEq`: the tagged script is the old script, from any tag. `rprogramIff`
  gives the same programs, and `rprocessSkel` the same final skeleton (so the same hot state).
* **Cold start** `startReady`: an untagged account is revised-ready exactly when it is ready.
  This is the step `o = none ⇒ Rready = ready` at the opening date. It has its own name so that
  it can be audited separately.
* `rdoneReady`: after a direct run, the account is revised-ready with the run's tag. An off-centre
  exit is a `Release` (`leftRelease`), as in `rrun`.
* `rfirstFinish`, `rfirstTail`, `rfirstWalk`, `rfirstUseLocal`: `firstFinish` … `firstUseLocal`
  of `Uniform2754ChainThreeNamedLocal` with `rexecute`, `rdiscount`, `rtelescope`, `rrunAfter`
  and `roneRate` in place of `execute`, `discount`, `telescope`, `runAfter` and `oneRate`. The
  output is `FirstOut` at the same opening price times `rtraceRate`.
* `Named.rcharge`, `Named.radmit`: `Named.charge` and `Named.admit` with `rtraceRate`.

Hypotheses are exactly those of `Named.admit`, so they are jointly satisfiable in the same way
(with `Nm = ∅` it is `Idle.admit` at the revised rates).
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ} {w : Contacts.Path}

/-- An account with every credit amount set to zero. -/
def skel : Account → Account
  | ordinary .fresh => ordinary .fresh
  | ordinary (.center _) => ordinary (.center 0)
  | ordinary (.gone d _) => ordinary (.gone d 0)
  | ordinary (.pin s t _) => ordinary (.pin s t 0)
  | marked u _ => marked u 0

theorem hotSkel (c : Account) : (skel c).hot = c.hot := by
  rcases c with ⟨_|_|_|_⟩|_ <;> rfl

theorem distantSkel (k : ℕ) (c : Account) : distant k (skel c) ↔ distant k c := by
  rcases c with ⟨_|_|_|_⟩|_ <;> exact Iff.rfl

variable {c c' : Account}

theorem hotOf (h : skel c = skel c') : c.hot = c'.hot := by
  rw [←hotSkel c,←hotSkel c',h]

theorem distantOf (h : skel c = skel c') (k : ℕ) : distant k c ↔ distant k c' := by
  rw [←distantSkel k c,←distantSkel k c',h]

theorem farSkel (h : skel c = skel c') (t : ℕ) : far c t = far c' t := by
  unfold far
  exact decide_eq_decide.mpr (distantOf h t)

theorem chooseSkel (h : skel c = skel c') (s : ℕ) (r : Run) (vs : List Visit) :
    choose s c r vs = choose s c' r vs := by
  simp only [choose,farSkel h]

theorem allowedSkel (h : skel c = skel c') (s : ℕ) (x : Act) :
    x.allowed s c ↔ x.allowed s c' := by
  cases x <;> simp only [Act.allowed,hotOf h,distantOf h]

theorem doneSkel (s : ℕ) (r : Run) (M M' : ℚ) :
    skel (ordinary (Credit.done s r M)) = skel (ordinary (Credit.done s r M')) := by
  unfold Credit.done; split <;> rfl

theorem targetSkel (h : skel c = skel c') (s : ℕ) (o : Option ℕ) (x : Act) :
    skel (x.target s c) = skel (x.rtarget s o c').2 := by
  cases x with
  | idle => exact h
  | direct r b => exact doneSkel s r _ _
  | ticket u b => rfl

theorem rscriptCons {g : ℕ} {i : Fin n} {m : Masks} {Xi : ℕ → Run} {o : Option ℕ}
    {c : Account} {b : ℕ} {bs : List ℕ} {y : List (Record (Fin n))} {ys : Atlas (Fin n)} :
    rscript g i m Xi o c (b::bs) (y::ys) = choose b c (Xi b) (readRow g b i (m b) y) ::
      rscript g i m Xi ((choose b c (Xi b) (readRow g b i (m b) y)).rtarget b o c).1
        ((choose b c (Xi b) (readRow g b i (m b) y)).rtarget b o c).2 bs ys := rfl

/-- The tagged script is the old script, from any tag, at accounts of equal skeleton. -/
theorem rscriptEq {g : ℕ} {i : Fin n} {m : Masks} {Xi : ℕ → Run} {bs : List ℕ} :
    ∀ {o : Option ℕ} {c c' : Account} {us : Atlas (Fin n)}, skel c = skel c' →
    rscript g i m Xi o c' bs us = script g i m Xi c bs us := by
  induction bs with
  | nil => intro o c c' us _; cases us <;> rfl
  | cons b bs ih =>
    intro o c c' us h
    cases us with
    | nil => rfl
    | cons y ys =>
      rw [rscriptCons,firstScript,chooseSkel h]
      exact congrArg _ (ih (targetSkel h b o _))

theorem rprogramIff {xs : List Act} :
    ∀ {s : ℕ} {o : Option ℕ} {c c' : Account}, skel c = skel c' →
    (rprogram s o c' xs ↔ program s c xs) := by
  induction xs with
  | nil => intro s o c c' _; exact Iff.rfl
  | cons x xs ih =>
    intro s o c c' h
    rw [rprogram,program]
    exact and_congr Iff.rfl (and_congr (allowedSkel h s x).symm (ih (targetSkel h s o x)))

theorem rprocessSkel {xs : List Act} :
    ∀ {s : ℕ} {o : Option ℕ} {c c' : Account}, skel c = skel c' →
    skel (rprocess s o c' xs).2 = skel (process s c xs) := by
  induction xs with
  | nil => intro s o c c' h; exact h.symm
  | cons x xs ih =>
    intro s o c c' h
    exact ih (targetSkel h s o x)

/-- **Cold start**: an untagged account is revised-ready exactly when it is ready. -/
theorem startReady {s : ℕ} {D : Finset Seed} {c : Account} (h : ready w s D c) :
    Rready w s D none c :=
  fun U sub => ⟨h U sub,fun _ _ _ e => by cases e⟩

/-- After a direct run the account is revised-ready with the run's tag (`leftRelease`). -/
theorem rdoneReady {s : ℕ} {D : Finset Seed} {r : Run} {M : ℚ}
    (rdy : ready w (s+4) D (.ordinary (Credit.done s r M)))
    (md : ∀ x∈D,Models (play x) w s r) (nz : r≠.dark) (v : r.valid) (stop : s+4≤36) :
    Rready w (s+4) D (runTag s r) (.ordinary (Credit.done s r M)) := by
  intro U sub
  refine ⟨rdy U sub,?_⟩
  intro rad d M' ho hg
  unfold runTag at ho
  split at ho
  · cases ho
  rename_i nt
  have live : ¬(r.atSlot 3).live = true := fun l => nt (Or.inr l)
  obtain rfl : (Choice.plain r).radius = rad := Option.some.inj ho
  have hd := rdy U sub
  unfold Credit.done at hg hd
  rw [if_neg live] at hg hd
  obtain ⟨rfl,rfl⟩ : s+r.finalBit = d ∧ directMass r M = M' := by
    cases hg; exact ⟨rfl,rfl⟩
  change s+r.finalBit ≤ s+4 ∧ Depart w U (s+r.finalBit) (directMass r M) at hd
  exact leftRelease (fun x hx => md x (sub hx)) nz v stop live hd.2.sparse

/-- `firstFinish` at the revised price. -/
theorem rfirstFinish {D : Finset Seed} {o : Option ℕ} {c : Account} {N : ℕ} {q : Lane} {F : ℚ}
    (h : Rready w 36 D o c) (size : D.card ≤ N) (le : rreserve N o c 36 q ≤ F) :
    FirstOut w D q c.hot F := by
  have v := (h D (Subset.refl _)).1
  refine ⟨(rsolvent (validSound v le_rfl) N 36 q).trans le,?_,?_⟩
  · rintro rfl
    refine le_trans ?_ le
    simp only [rreserve,if_true,settle,Bool.false_eq_true,if_false]
    split
    · exact Nat.cast_le.mpr size
    rename_i z
    exact unused v (fun e => False.elim (z e))
  · intro hq U sub g plain key start
    have e : rreserve N o c 36 q = rprice o c (far c 36) := by
      rcases hq with rfl|rfl <;> simp [rreserve,earliest]
    obtain ⟨W,inp,cap⟩ := rdiscount (h U sub) g plain start key
    exact ⟨W,inp,cap.trans (by rw [←e]; exact le)⟩

/-- `firstTail` at the revised price: the replacement account `d` with tag `o`. -/
theorem rfirstTail {g : ℕ} {m : Masks} {X : Tracks n} {z : Lanes n} {i : Fin n} {D : Finset Seed}
    {N : ℕ} {s : ℕ} {c d : Account} {o : Option ℕ} {bs : List ℕ} {us : Atlas (Fin n)} {M : ℚ}
    (size : D.card ≤ N) (dates : calendar s bs) (ok : compatible g m X z bs us)
    (exec : program s c (script g i m (X i) c bs us))
    (rd : ∀ x∈D,reads (play x) w s (script g i m (X i) c bs us))
    (e : d.hot = c.hot) (rdy : Rready w s D o d) (s36 : s ≤ 36)
    (le : rreserve N o d s (backward g m X z bs us i) ≤ M) :
    FirstOut w D (z i) (process s c (script g i m (X i) c bs us)).hot
      (M * rtraceRate g m X z i bs us) := by
  obtain ⟨p',r',h'⟩ := firstTransport (w:=w) dates e.symm exec
  have eq : rscript g i m (X i) o d bs us = script g i m (X i) d bs us := rscriptEq rfl
  have rp : rprogram s o d (rscript g i m (X i) o d bs us) := by
    rw [eq]; exact (rprogramIff rfl).mpr p'
  have fin := rexecute rdy rp (fun x hx => by rw [eq]; exact r' _ (rd x hx))
  have tel := rtelescope (N:=N) (validSound (rdy D (Subset.refl _)).1 s36) dates ok rp
  have out := rfirstFinish fin size (tel.trans (mul_le_mul_of_nonneg_right le rtraceNN))
  have hh : (rprocess s o d (rscript g i m (X i) o d bs us)).2.hot =
      (process s d (script g i m (X i) d bs us)).hot := by
    rw [eq]; exact hotOf (rprocessSkel rfl)
  rw [h',←hh]
  exact out

/-- `firstWalk` at the revised price. -/
theorem rfirstWalk {g : ℕ} {m : Masks} {X : Tracks n} {z : Lanes n} {i : Fin n} {D : Finset Seed}
    {N : ℕ} {Rv : ℚ} {b0 E : ℕ} (size : D.card ≤ N) {bs : List ℕ} :
    ∀ {s : ℕ} {c : Account} {us : Atlas (Fin n)},
    calendar s bs → compatible g m X z bs us →
    program s c (script g i m (X i) c bs us) →
    (∀ x∈D,reads (play x) w s (script g i m (X i) c bs us)) →
    c.hot = false →
    (backward g m X z bs us i ≠ .none →
      FirstUse w D b0 E Rv ∧ E ≤ earliest s (backward g m X z bs us i) ∧ b0 ≤ s) →
    FirstOut w D (z i) (process s c (script g i m (X i) c bs us)).hot
      ((if backward g m X z bs us i = .none then (N:ℚ) else Rv) *
        rtraceRate g m X z i bs us) := by
  induction bs with
  | nil =>
    intro s c us dates ok exec rd cold inv
    have hb : backward g m X z [] us i = z i := by cases us <;> rfl
    have hs : script g i m (X i) c [] us = [] := by cases us <;> rfl
    have ht : rtraceRate g m X z i [] us = 1 := by cases us <;> rfl
    rw [hb] at inv
    rw [hb,hs,ht,mul_one]
    change FirstOut w D (z i) c.hot _
    by_cases hz : z i = .none
    · rw [if_pos hz]
      refine ⟨Nat.cast_nonneg _,fun _ => Nat.cast_le.mpr size,fun h => ?_⟩
      rcases h with h|h <;> rw [hz] at h <;> cases h
    · rw [if_neg hz]
      obtain ⟨ce,_,_⟩ := inv hz
      refine ⟨ce.low,fun h => absurd h hz,fun _ U sub o plain key start => ?_⟩
      have op : o = .pending := by
        rcases plain with rfl|rfl
        · rfl
        · rw [cold] at key; exact absurd key (by decide)
      subst op
      refine ⟨_,(ce.restrict sub).input (N:=(N:ℚ))
        (by exact_mod_cast (card_le_card sub).trans size) (fun x hx e => ?_),?_⟩
      · exact absurd ((start x hx).mp e) (by decide)
      · exact le_of_eq rfl
  | cons b bs ih =>
    intro s c us dates ok exec rd cold inv
    cases us with
    | nil => simp [compatible] at ok
    | cons y ys =>
      obtain ⟨hb,sm,next⟩ := dates
      subst hb
      rw [compatible] at ok
      have hb : backward g m X z (b::bs) (y::ys) i =
          (view (X i b) (readRow g b i (m b) y)).advances (decide (b=32))
            (backward g m X z bs ys i) := rfl
      have a : (view (X i b) (readRow g b i (m b) y)).agrees (backward g m X z bs ys i) :=
        ok.1 i
      rw [hb] at inv
      rw [hb]
      rw [firstScript,program] at exec
      obtain ⟨_,allowed,rest⟩ := exec
      have rd' : ∀ x∈D,(choose b c (X i b) (readRow g b i (m b) y)).real b (play x) w ∧
          reads (play x) w (b+4) (script g i m (X i)
            ((choose b c (X i b) (readRow g b i (m b) y)).target b c) bs ys) := by
        intro x hx
        have q := rd x hx
        rw [firstScript,reads] at q
        exact q
      have htr : rtraceRate g m X z i (b::bs) (y::ys) =
          roneRate b (X i b) (readRow g b i (m b) y) (backward g m X z bs ys i) *
            rtraceRate g m X z i bs ys := rfl
      rw [firstScript,process,htr]
      set q := backward g m X z bs ys i with hq
      generalize X i b = r at allowed rd' rest a inv ⊢
      generalize readRow g b i (m b) y = vs at allowed rd' rest a inv ⊢
      by_cases k : r = .dark
      · subst k
        cases vs with
        | nil =>
          have hc : choose b c .dark [] = .idle := by simp [choose]
          have hv : view .dark [] = .idle := by simp [view]
          have hone : roneRate b .dark [] q = 1 := by simp [roneRate]
          rw [hc] at rd' rest
          rw [hv] at a inv
          rw [hc,hv,hone,one_mul]
          have nc : q ≠ .centered := fun h => by
            have := a.1.mpr h
            simp [Operation.finishes] at this
          obtain ⟨iff,mono⟩ := firstIdle (q:=q) sm nc
          simp only [iff]
          refine ih next ok.2 rest (fun x hx => (rd' x hx).2) cold ?_
          intro hq'
          obtain ⟨ce,ea,bb⟩ := inv (fun h => hq' (iff.mp h))
          exact ⟨ce,ea.trans (mono hq'),by omega⟩
        | cons u us' =>
          have hc : choose b c .dark (u::us') = .ticket u (far c (u.date+1+u.grade)) := by
            simp [choose]
          have hone : roneRate b .dark (u::us') q = markRate u q := by simp [roneRate]
          rw [hc] at allowed rd' rest
          rw [hc,hone]
          have ord : u.block = b := by
            simp only [Act.allowed] at allowed
            exact allowed.2.1
          have real : ∀ x∈D,u.holds (play x) w := fun x hx => (rd' x hx).1
          have step : ∀ l : Lane, (view .dark (u::us')).advances (decide (b=32)) q = l →
              l ≠ .none → E ≤ earliest b l → b0 ≤ b →
              E ≤ u.date+1+u.grade → max b0 (E-4) ≤ u.date →
              FirstUse w D b0 E Rv →
              FirstOut w D (z i) (process (b+4) ((Act.ticket u (far c (u.date+1+u.grade))).target b c)
                (script g i m (X i) ((Act.ticket u (far c (u.date+1+u.grade))).target b c)
                  bs ys)).hot
                ((if (view .dark (u::us')).advances (decide (b=32)) q = .none then (N:ℚ)
                  else Rv) * (markRate u q * rtraceRate g m X z i bs ys)) := by
            intro l hl ln _ _ age lo ce
            have rdy := startReady (ce.markReady ord real lo age)
            have le : rreserve N none (.marked u Rv) (b+4) q ≤ Rv * markRate u q := by
              rw [rreserve_eq (fun _ _ _ e => by cases e)]
              exact markAfter ce.low ord
            have out := rfirstTail (d:=.marked u Rv) size next ok.2 rest
              (fun x hx => (rd' x hx).2) rfl rdy sm le
            rw [hl,if_neg ln,←mul_assoc]
            exact out
          by_cases nw : u.now
          · have hp : (view .dark (u::us')).advances (decide (b=32)) q = .a := by
              simp [view,nw,Operation.advances]
            obtain ⟨ce,ea,bb⟩ := inv (by rw [hp]; decide)
            rw [hp] at ea
            have ea' : E ≤ b := ea
            refine step .a hp (by decide) ea bb (by unfold Visit.date; omega)
              (max_le (by unfold Visit.date; omega) (by unfold Visit.date; omega)) ce
          · have hp : (view .dark (u::us')).advances (decide (b=32)) q = .b := by
              simp [view,nw,Operation.advances]
            obtain ⟨ce,ea,bb⟩ := inv (by rw [hp]; decide)
            rw [hp] at ea
            have ea' : E ≤ b+4 := by
              simp only [earliest] at ea
              split_ifs at ea <;> omega
            unfold Visit.now at nw
            refine step .b hp (by decide) ea bb (by unfold Visit.date; omega)
              (max_le (by unfold Visit.date; omega) (by unfold Visit.date; omega)) ce
      · have hc : choose b c r vs = .direct r (far c (b+r.first)) := by simp [choose,k]
        have hone : roneRate b r vs q = rrunRate b r q := by simp [roneRate,k]
        rw [hc] at allowed rd' rest
        rw [hc,hone]
        simp only [Act.allowed] at allowed
        obtain ⟨cen,v,_,_⟩ := allowed
        have cz : (r.atSlot 0).central = false := cen.symm.trans cold
        have toll : r.toll = 1 := by
          cases r with
          | dark => exact absurd rfl k
          | initial j =>
            exfalso
            simp only [Run.atSlot] at cz
            split_ifs at cz <;> first | omega | exact absurd cz (by decide)
          | _ => rfl
        have hp : (view r vs).advances (decide (b=32)) q = .a := by
          unfold view
          rw [if_neg k,if_neg (by rw [cz]; decide)]
          split <;> rfl
        have f : (view r vs).finishes = (r.atSlot 3).live := by
          simp only [view,if_neg k]
          split_ifs <;> simp_all [Operation.finishes]
        obtain ⟨ce,ea,_⟩ := inv (by rw [hp]; decide)
        rw [hp] at ea
        have ea' : E ≤ b := ea
        have md : ∀ x∈D,Models (play x) w b r := fun x hx => (rd' x hx).1
        have rdy := rdoneReady (ce.directReady md toll v sm (by omega)) md k v sm
        have le : rreserve N (runTag b r) (.ordinary (Credit.done b r Rv)) (b+4) q ≤
            Rv * rrunRate b r q :=
          rrunAfter ce.low v k (by rw [←f]; exact a.1)
        have e : (Account.ordinary (Credit.done b r Rv)).hot =
            ((Act.direct r (far c (b+r.first))).target b c).hot :=
          (doneHot r Rv).trans (doneHot r _).symm
        have out := rfirstTail size next ok.2 rest (fun x hx => (rd' x hx).2) e rdy sm le
        rw [hp,if_neg (show Lane.a ≠ Lane.none by decide),←mul_assoc]
        exact out

/-- `firstUseLocal` at the revised price. -/
theorem rfirstUseLocal {g : ℕ} {m : Masks} {X : Tracks n} {z : Lanes n} {i : Fin n}
    {D : Finset Seed} {N : ℕ} {Rv : ℚ} {s : ℕ} {c : Account} {bs : List ℕ}
    {us : Atlas (Fin n)} (size : D.card ≤ N) (dates : calendar s bs)
    (ok : compatible g m X z bs us)
    (exec : program s c (script g i m (X i) c bs us))
    (rd : ∀ x∈D,reads (play x) w s (script g i m (X i) c bs us)) (cold : c.hot = false)
    (cert : backward g m X z bs us i ≠ .none →
      FirstUse w D s (earliest s (backward g m X z bs us i)) Rv) :
    FirstOut w D (z i) (process s c (script g i m (X i) c bs us)).hot
      ((if backward g m X z bs us i = .none then (N:ℚ) else Rv) *
        rtraceRate g m X z i bs us) :=
  rfirstWalk size dates ok exec rd cold (fun h => ⟨cert h,le_rfl,le_rfl⟩)

namespace Named
open Coins.Density
local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _
variable {B s : ℕ} {bs : List ℕ} {K T : Finset (Fin n)} {S : Fin n → Finset Seed} {g : ℕ}
    {c : Fin n → Account} {t : Tape} {v : DrawRanks n} {x : Fin n → Seed} {u : Archive n}

/-- `Named.charge` with the revised trace rate. -/
def rcharge (Nm : Finset (Fin n)) (Rf : Fin n → Lane → ℚ) (d : Fin n → ℚ)
    (S : Fin n → Finset Seed) (c : Fin n → Account) (s g : ℕ) (bs : List ℕ)
    (T K : Finset (Fin n)) (E : ℕ → ℕ → ℚ) (u : Archive n) : ℚ :=
  if K⊆T then
    (∏ i,debit Nm Rf d S c s i (u.initial g bs T K i)) *
      (∏ i,rtraceRate g u.masks u.tracks (terminalLane T K) i bs u.rows) * E K.card (T.card-K.card)
  else 0

/-- **Named.radmit**: `Named.admit` at the revised price. -/
theorem radmit {d : Fin n → ℚ} (lim : Limits s S c d) {E : ℕ → ℕ → ℚ}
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
      rcharge Nm Rf d S c s g bs T K E u := by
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
  · simp [rcharge,k,zeroIfMissing k,avg]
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
  let τ (i : Fin n) := rtraceRate g u.masks u.tracks (terminalLane T K) i bs u.rows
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
      have f := rfirstUseLocal (w:=goal B t) (z:=terminalLane T K) (N:=(S i).card)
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
      have f := rfirstTail (w:=goal B t) (d:=c' i) (o:=none) (N:=(Density.expand S A i).card)
        (M:=reserve (Density.expand S A i).card (c' i) s (l i))
        (card_le_card (Dsub i)) dates yes'.2.2 pr rd rfl (startReady rdy) low
        (by rw [rreserve_eq (fun _ _ _ e => by cases e),lane i])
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
  unfold rcharge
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

#print axioms Coins.Account.rscriptEq
#print axioms Coins.Account.rprogramIff
#print axioms Coins.Account.rprocessSkel
#print axioms Coins.Account.startReady
#print axioms Coins.Account.rdoneReady
#print axioms Coins.Account.rfirstFinish
#print axioms Coins.Account.rfirstTail
#print axioms Coins.Account.rfirstWalk
#print axioms Coins.Account.rfirstUseLocal
#print axioms Coins.Account.Named.radmit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
