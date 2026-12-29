import Uniform2754ChainRepairPhysicalLedger
import Uniform2754ChainThreeFirstUse

/-!
New module (no old counterpart). The local lemma (L) of
`docs/reduction/ThreeGridNamedAccounts.md`, sections "A local lemma for the physical count" and
"Changing the account at the first action": one named label, paid on its first action.

Fix one label `i` of a compatible archive row (`calendar s bs`, `compatible g m X z bs us`), its
actual cold account `c` and script `script g i m (X i) c bs us`, and the physical seeds `D` that
read the script. Write `p` for the opening lane `backward g m X z bs us i` and `τ` for
`traceRate g m X z i bs us`. Given a first-use certificate `FirstUse w D s (earliest s p) R`
whenever `p ≠ none`, the label satisfies `FirstOut` at the price `F = f(p) τ`, where `f(none) = N` and
`f(p) = R` otherwise:
* `0 ≤ F`;
* at terminal lane none, `|D| ≤ F`;
* at terminal lane B or centered, every subset with the terminal start condition has a terminal
  `Flex.Input` at fee at most `F`.
These are the per-label inputs of `paidUsing` (`firstPaid`, `firstOff`).

The proof follows the note. Initial idle words keep the account and do not lower the earliest
lane date (`firstIdle`). At the first action the account is replaced by the certificate account:
`Credit.done s r R` for a direct run (`FirstUse.directReady`, `runAfter`) or `marked u R` for a
ticket (`FirstUse.markReady`, `markAfter`). The tail script is transported to the new account
(`firstSwap`, `firstTransport`: same reads, programs and final hot state, though the discount flags
may differ), then `execute`, `telescope` and the terminal step of `finalCap` apply (`firstTail`,
`firstFinish`). With no action, `FirstUse.input` gives the terminal input.

The lemma keeps the excluded lanes A and centered as data: it holds for every opening lane, and
the exclusions matter only to the fold that prices `f`. Hypotheses are jointly satisfiable:
the archive facts are those produced by `staged`/`compatible` for every admitted archive, and
`FirstUse w D b E R` holds with `R = D.card * 2^44` for every `D`, `b`, `E`
(`Coins.firstUse_card`).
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
open PhysicalRanks Paired Wide.Repair.Hybrid
variable {n : ℕ} {w : Contacts.Path}

/-- Per-label output of the local lemma: what `paidUsing` asks of one label at price `F`. -/
def FirstOut (w : Contacts.Path) (D : Finset Seed) (q : Lane) (hot : Bool) (F : ℚ) : Prop :=
  0 ≤ F ∧ (q = .none → (D.card:ℚ) ≤ F) ∧
  ((q = .b ∨ q = .centered) → ∀ U ⊆ D, ∀ o : Status, (o = .pending ∨ o = .centered) →
    o.live = hot → (∀ x∈U,(play x).site 36 = w.site 36 ↔ o.live = true) →
    ∃ W, Flex.Input play w U o W ∧ W (!o.live) ≤ F)

/-- Choices at two accounts of equal hot state: same real predicate, equivalent allowed
predicate, equal target hot state (Named accounts, "Changing the account at the first action"). -/
theorem firstSwap {s : ℕ} {c d : Account} {r : Run} {vs : List Visit} (e : c.hot = d.hot)
    (ok : (choose s c r vs).allowed s c) :
    (choose s d r vs).allowed s d ∧
    (∀ a w, (choose s c r vs).real s a w → (choose s d r vs).real s a w) ∧
    ((choose s c r vs).target s c).hot = ((choose s d r vs).target s d).hot := by
  by_cases k : r = .dark
  · subst k
    cases vs with
    | nil =>
      simp only [choose,if_true,Act.allowed] at ok
      refine ⟨?_,fun _ _ h => h,e⟩
      simp only [choose,if_true,Act.allowed]
      exact e.symm.trans ok
    | cons v vs =>
      simp only [choose,if_true,Act.allowed] at ok
      refine ⟨?_,fun _ _ h => h,rfl⟩
      simp only [choose,if_true,Act.allowed]
      exact ⟨e.symm.trans ok.1,ok.2.1,due⟩
  · have o := ok
    simp only [choose,if_neg k,Act.allowed] at o
    refine ⟨?_,fun a w h => ?_,?_⟩
    · simp only [choose,if_neg k,Act.allowed]
      exact ⟨e.symm.trans o.1,o.2.1,o.2.2.1,due⟩
    · simp only [choose,if_neg k] at h ⊢
      exact h
    · simp only [choose,if_neg k,Act.target]
      exact (doneHot r _).trans (doneHot r _).symm

/-- One word of `script`, as an equation (`rw [script]` may pick the catch-all case). -/
theorem firstScript {g : ℕ} {i : Fin n} {m : Masks} {Xi : ℕ → Run} {c : Account} {b : ℕ}
    {bs : List ℕ} {y : List (Record (Fin n))} {ys : Atlas (Fin n)} :
    script g i m Xi c (b::bs) (y::ys) = choose b c (Xi b) (readRow g b i (m b) y) ::
      script g i m Xi ((choose b c (Xi b) (readRow g b i (m b) y)).target b c) bs ys := rfl

/-- Transport of a script to an account of equal hot state (Named accounts, "Changing the
account at the first action"): programs, reads and the final hot state carry over. -/
theorem firstTransport {g : ℕ} {i : Fin n} {m : Masks} {Xi : ℕ → Run} {bs : List ℕ} :
    ∀ {s : ℕ} {c d : Account} {us : Atlas (Fin n)}, calendar s bs → c.hot = d.hot →
    program s c (script g i m Xi c bs us) →
    program s d (script g i m Xi d bs us) ∧
    (∀ a, reads a w s (script g i m Xi c bs us) → reads a w s (script g i m Xi d bs us)) ∧
    (process s c (script g i m Xi c bs us)).hot = (process s d (script g i m Xi d bs us)).hot := by
  induction bs with
  | nil =>
    intro s c d us dates e p
    have q : s = 36 := dates
    cases us <;> exact ⟨q,fun _ _ => trivial,e⟩
  | cons b bs ih =>
    intro s c d us dates e p
    cases us with
    | nil =>
      have q : s = 36 := p
      obtain ⟨_,sm,_⟩ := dates
      exact absurd sm (by omega)
    | cons y ys =>
      obtain ⟨hb,sm,next⟩ := dates
      subst hb
      rw [firstScript,program] at p
      obtain ⟨_,ok,rest⟩ := p
      obtain ⟨ok',re,he⟩ := firstSwap e ok
      obtain ⟨p',r',h'⟩ := ih next he rest
      rw [firstScript,firstScript,program,process,process]
      refine ⟨⟨sm,ok',p'⟩,?_,h'⟩
      intro a ra
      rw [reads] at ra
      rw [reads]
      exact ⟨re a w ra.1,r' a ra.2⟩

/-- An idle word keeps lane none exactly and does not lower the earliest lane date (Named
accounts, "Peel off the initial idle words"; `advances` against `earliest`). -/
theorem firstIdle {s : ℕ} {q : Lane} (sm : s+4 ≤ 36) (nc : q ≠ .centered) :
    (Operation.idle.advances (decide (s=32)) q = .none ↔ q = .none) ∧
    (q ≠ .none → earliest s (Operation.idle.advances (decide (s=32)) q) ≤ earliest (s+4) q) := by
  by_cases h : s = 32
  · subst h; cases q <;> simp_all [Operation.advances,earliest]
  · have h36 : s ≠ 36 := by omega
    have h4 : s+4 ≠ 36 := by omega
    cases q <;> simp_all [Operation.advances,earliest]

/-- The terminal step of `finalCap` for one label: a ready account at 36 whose reserve is at
most `F` gives `FirstOut` at `F` (`discount` on selected subsets, `unused` outside). -/
theorem firstFinish {D : Finset Seed} {c : Account} {N : ℕ} {q : Lane} {F : ℚ}
    (h : ready w 36 D c) (size : D.card ≤ N) (le : reserve N c 36 q ≤ F) :
    FirstOut w D q c.hot F := by
  have v := h D (Subset.refl _)
  refine ⟨(solvent (validSound v le_rfl) N 36 q).trans le,?_,?_⟩
  · rintro rfl
    refine le_trans ?_ le
    simp only [reserve,if_true,settle,Bool.false_eq_true,if_false]
    split
    · exact Nat.cast_le.mpr size
    rename_i z
    exact unused v (fun e => False.elim (z e))
  · intro hq U sub o plain key start
    have e : reserve N c 36 q = price c (far c 36) := by
      rcases hq with rfl|rfl <;> simp [reserve,earliest]
    obtain ⟨W,inp,cap⟩ := discount (h U sub) o plain start key
    exact ⟨W,inp,cap.trans (by rw [←e]; exact le)⟩

/-- After the first action: the replacement account `d`, ready at `s`, carries the tail
(`firstTransport`, `execute`, `telescope`, `firstFinish`). -/
theorem firstTail {g : ℕ} {m : Masks} {X : Tracks n} {z : Lanes n} {i : Fin n} {D : Finset Seed}
    {N : ℕ} {s : ℕ} {c d : Account} {bs : List ℕ} {us : Atlas (Fin n)} {M : ℚ}
    (size : D.card ≤ N) (dates : calendar s bs) (ok : compatible g m X z bs us)
    (exec : program s c (script g i m (X i) c bs us))
    (rd : ∀ x∈D,reads (play x) w s (script g i m (X i) c bs us))
    (e : d.hot = c.hot) (rdy : ready w s D d) (s36 : s ≤ 36)
    (le : reserve N d s (backward g m X z bs us i) ≤ M) :
    FirstOut w D (z i) (process s c (script g i m (X i) c bs us)).hot
      (M * traceRate g m X z i bs us) := by
  obtain ⟨p',r',h'⟩ := firstTransport (w:=w) dates e.symm exec
  have fin := execute rdy p' (fun x hx => r' _ (rd x hx))
  have tel := telescope (N:=N) (validSound (rdy D (Subset.refl _)) s36) dates ok p'
  have o := firstFinish fin size (tel.trans (mul_le_mul_of_nonneg_right le traceNN))
  rw [h']
  exact o

/-- The firstWalk to the first action (Named accounts, "Changing the account at the first action",
cases Direct, Ticket and No action), with the invariant that the certificate date `E` is at
most the earliest date of the current lane. -/
theorem firstWalk {g : ℕ} {m : Masks} {X : Tracks n} {z : Lanes n} {i : Fin n} {D : Finset Seed}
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
        traceRate g m X z i bs us) := by
  induction bs with
  | nil =>
    intro s c us dates ok exec rd cold inv
    have hb : backward g m X z [] us i = z i := by cases us <;> rfl
    have hs : script g i m (X i) c [] us = [] := by cases us <;> rfl
    have ht : traceRate g m X z i [] us = 1 := by cases us <;> rfl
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
      rw [firstScript,process,traceRate]
      set q := backward g m X z bs ys i with hq
      generalize X i b = r at allowed rd' rest a inv ⊢
      generalize readRow g b i (m b) y = vs at allowed rd' rest a inv ⊢
      by_cases k : r = .dark
      · subst k
        cases vs with
        | nil =>
          -- No action at this word: idle, the account and the certificate are kept.
          have hc : choose b c .dark [] = .idle := by simp [choose]
          have hv : view .dark [] = .idle := by simp [view]
          have hone : oneRate b .dark [] q = 1 := by simp [oneRate]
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
          -- Ticket: the first visit of the row is the first mark.
          have hc : choose b c .dark (u::us') = .ticket u (far c (u.date+1+u.grade)) := by
            simp [choose]
          have hone : oneRate b .dark (u::us') q = markRate u q := by simp [oneRate]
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
                  else Rv) * (markRate u q * traceRate g m X z i bs ys)) := by
            intro l hl ln _ _ age lo ce
            have rdy := ce.markReady ord real lo age
            have le : reserve N (.marked u Rv) (b+4) q ≤ Rv * markRate u q := markAfter ce.low ord
            have out := firstTail (d:=.marked u Rv) size next ok.2 rest (fun x hx => (rd' x hx).2) rfl rdy sm le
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
      · -- Direct: a cold non-dark run has toll one and incoming lane A.
        have hc : choose b c r vs = .direct r (far c (b+r.first)) := by simp [choose,k]
        have hone : oneRate b r vs q = runRate b r q := by simp [oneRate,k]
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
        have rdy := ce.directReady md toll v sm (by omega)
        have le : reserve N (.ordinary (Credit.done b r Rv)) (b+4) q ≤ Rv * runRate b r q :=
          runAfter ce.low v k (by rw [←f]; exact a.1)
        have e : (Account.ordinary (Credit.done b r Rv)).hot =
            ((Act.direct r (far c (b+r.first))).target b c).hot :=
          (doneHot r Rv).trans (doneHot r _).symm
        have out := firstTail size next ok.2 rest (fun x hx => (rd' x hx).2) e rdy sm le
        rw [hp,if_neg (show Lane.a ≠ Lane.none by decide),←mul_assoc]
        exact out

/-- **(L) firstUseLocal** (Named accounts, "A local lemma for the physical count"): one named
label with cold account, certified at its opening lane `p` with date `earliest s p`, is paid at
`f(p) τ` with `f(none) = N`, `f(p) = R` otherwise. -/
theorem firstUseLocal {g : ℕ} {m : Masks} {X : Tracks n} {z : Lanes n} {i : Fin n}
    {D : Finset Seed} {N : ℕ} {Rv : ℚ} {s : ℕ} {c : Account} {bs : List ℕ}
    {us : Atlas (Fin n)} (size : D.card ≤ N) (dates : calendar s bs)
    (ok : compatible g m X z bs us)
    (exec : program s c (script g i m (X i) c bs us))
    (rd : ∀ x∈D,reads (play x) w s (script g i m (X i) c bs us)) (cold : c.hot = false)
    (cert : backward g m X z bs us i ≠ .none →
      FirstUse w D s (earliest s (backward g m X z bs us i)) Rv) :
    FirstOut w D (z i) (process s c (script g i m (X i) c bs us)).hot
      ((if backward g m X z bs us i = .none then (N:ℚ) else Rv) *
        traceRate g m X z i bs us) :=
  firstWalk size dates ok exec rd cold (fun h => ⟨cert h,le_rfl,le_rfl⟩)

/-- `FirstOut` at a selected label gives the input `paidUsing` asks for (as in `finalCap`). -/
theorem firstPaid {T K : Finset (Fin n)} {S : Fin n → Finset Seed} {i : ↥T} {hot : Bool} {F : ℚ}
    (o : FirstOut w (S i.val) (terminalLane T K i.val) hot F) (key : i.val∈K ↔ hot = true) :
    ∃ W : Bool → ℚ,Flex.Input play w (selectedSeeds w S T K i) (orient T K i) W ∧
      W (!(orient T K i).live) ≤ F := by
  have eq : (orient T K i).live = hot := by
    rw [orient]; split
    · exact (key.mp (by assumption)).symm
    rename_i l
    exact (Bool.eq_false_iff.mpr (mt key.mpr l)).symm
  have plain : orient T K i = .pending ∨ orient T K i = .centered := by
    rw [orient]; split <;> simp
  have lane : terminalLane T K i.val = .b ∨ terminalLane T K i.val = .centered := by
    unfold terminalLane
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact absurd i.property (by assumption)
  refine o.2.2 lane (selectedSeeds w S T K i) (filter_subset _ _) _ plain eq ?_
  intro x p
  exact (mem_filter.mp p).2.trans (key.trans (iff_of_eq (congrArg (·=true) eq.symm)))

/-- `FirstOut` at an unselected label gives the outside bound of `paidUsing`. -/
theorem firstOff {T K : Finset (Fin n)} {D : Finset Seed} {i : Fin n} {hot : Bool} {F : ℚ}
    (o : FirstOut w D (terminalLane T K i) hot F) (k : K ⊆ T) (ni : i∉T) : (D.card:ℚ) ≤ F :=
  o.2.1 (by simp [terminalLane,ni,mt (@k i) ni])

end Coins.Account

#print axioms Coins.Account.firstSwap
#print axioms Coins.Account.firstScript
#print axioms Coins.Account.firstTransport
#print axioms Coins.Account.firstIdle
#print axioms Coins.Account.firstFinish
#print axioms Coins.Account.firstTail
#print axioms Coins.Account.firstWalk
#print axioms Coins.Account.firstUseLocal
#print axioms Coins.Account.firstPaid
#print axioms Coins.Account.firstOff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
