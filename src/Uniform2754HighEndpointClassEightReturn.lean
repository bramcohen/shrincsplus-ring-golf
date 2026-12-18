/-
Class 8 at span 11: the end-mark question, stated against `keepLength`, `core`, the role map
and the return census, and the half of it that holds proved (danieljperry-c1, D1 endpoints).

**What the two dropped marks are.**  `Cover.role` sends a mark on a level-≤9 end tile
(`x = 0` or `x = size i`) to `Sum.inr false/true` and every other mark to its key.  That is a
device for *injectivity* (`roleUnique`), not a statement that those marks carry no label: every
mark has a key in `Fin n`.  `core` drops the marks on level-≤9 end tiles; `keepLength` shows at
most two are dropped; `keptCode` then certifies `m - 2` distinct owners.  The only way two marks
of a span-11 complete cover can share a key is a *return* (`returnInfo`, `GapEdges.side`): the
key's first mark (its head) sits on a level-≤9 end tile and a later mark sits at level 10, and
then `census` gives `xs.length = (owners xs).card + (repeatedSet xs).card` with at most two
returning keys.

**Precise statement of the end-mark bound.**  For a realization `xs` of size `m`:

  (EM)  each end mark contributes its own label, i.e. `(owners xs).card = m`.

(EM) holds exactly when no key returns (`repeatedSet xs = ∅`), and fails exactly when one does:
then `(owners xs).card = m - r` with `r = (repeatedSet xs).card ∈ {1, 2}` (`ownersOfReturn`).
So the trim to `m - 2` is needed only on the return event, and the review's split of class 8
into `c` alias steps and `k` distinct labels (`coeff c k · M[k] / 1024^c`, `c ≤ 2`) is the same
split, with `c = r`.

**Proved here.**
* `menuCodeOfNoReturn`, `fixedCodeOfNoReturn`, `bySizeNoReturn`: `menuCode`/`fixedCode`/
  `bySizeBound` with the hypothesis `h ≤ 10 ∨ m ≤ 11` replaced by "no key returns".  On that
  event a size-`m` class-8 cover is priced at the full degree `m` (`orderedCost univ rate m`),
  i.e. at the review's `M[m]`, at every `m` and at span 11.
* `bySizeSplit`: the size-`m` event is at most the no-return part plus the return part.
* `bySizeReturn_le`: the return part is at most the existing trimmed price (`bySizePruned`).
* `classEightLift`: the two combined, at span 11 and any `m ≥ 12`.

**Not proved: the return discount.**  On the return event Lean certifies `m - r` owners and
nothing about the second mark of the returning key; the per-realization interface `each`
bounds a shape by `Q · ∏_{a ∈ owners} rate a`, one rate per key, so it cannot see the extra
event "the same key is also a marker at level 10 near the boundary".  The review prices that
event at `1/1024` per return.  The missing statement is therefore an *upper* bound on returns,
not a lower bound on end marks:

  (RD)  probability (bySizeReturn … 11 m A) ≤ Σ_{r=1,2} (returnTemplates r m) · Q ·
          orderedCost univ rate (m - r) · (1/1024)^r,

which has to come from the tapes model (the same place `each` comes from), alongside
ProjectedSound.

**Class 8 closes at the review's price iff (RD).**  Ledger figures (class 8, 654 cells, j = 26..34,
ticks; details in Uniform2754HighEndpointClassEightDegree.md, section 6):
booked 3,021,822, which is the review's total price exactly.  The no-return part with the sharp
count is 2.687e6 with the review's factor of two (`markDouble`), which is its `c = 0` term to the
digit, and 1.344e6 without it; `bySizeNoReturn` bounds the latter, and whether the factor of two is
needed is itself a ProjectedSound question.  The return part is 3.337e5 at 1/1024 per return
(the review's `c = 1, 2` terms), 5.45e8 at 1/24 (`GapEdges.aliasFee`, the gap route's bound) and
up to 4.39e8 undiscounted at degree m - 2 (`bySizeReturn_le`).  So the slack for (RD) is between
none and about 5x of 1/1024, and the gap route's 1/24 is about 180x the whole booking: (RD) needs
the generation-ten argument (a returning key's second marker lands on one of 1024 sites), not the
alias-fee bound.

No `sorry`.
-/
import Uniform2754ChainLateProofDegree

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

section
variable {n t h : ℕ} {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}

/-- `menuCode` without the size restriction, on covers in which no key returns. -/
theorem menuCodeOfNoReturn (e : Cover.Complete f p t h xs) (hh : h≤11)
    (none : repeatedSet xs = ∅) :
    xs.map Cover.forget ∈ Cover.routes h (min h (xs.length-1)) xs.length (-1) 0 ∧
    owners xs ∈ (univ : Finset (Fin n)).powersetCard xs.length ∧
    ∃ σ : Equiv.Perm (Fin xs.length), keys (owners xs) σ=xs.map Cover.Mark.key := by
  have size : (owners xs).card=xs.length := by
    have q := census e hh
    rw [none,card_empty,add_zero] at q
    exact q.symm
  refine ⟨Cover.enumerated e hh,mem_powersetCard.mpr ⟨subset_univ _,size⟩,?_⟩
  exact encodeKeys (xs.map Cover.Mark.key) (owners xs) (by simp)
    (fun a => by simp [owners]) (by simp [size])

/-- (EM) fails exactly on returns: the owner count drops by the number of returning keys. -/
theorem ownersOfReturn (e : Cover.Complete f p t h xs) (hh : h≤11) :
    (owners xs).card = xs.length - (repeatedSet xs).card ∧
      ((repeatedSet xs = ∅) ↔ (owners xs).card = xs.length) := by
  have q := census e hh
  refine ⟨by omega,⟨fun z => by rw [z,card_empty] at q;omega,fun z => ?_⟩⟩
  have : (repeatedSet xs).card = 0 := by omega
  exact card_eq_zero.mp this
end

variable (k : Fin 3) {n i h m : ℕ} (x : Ticket)

def shapeEventNR (i h : ℕ) (A : Bucket n → Prop) (g : List Cover.Tile) (b : Bucket n) :=
  A b ∧ ∃ xs, realization k x i h b xs ∧ xs.map Cover.forget=g ∧ repeatedSet xs = ∅

theorem fixedCodeOfNoReturn (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop) (g : List Cover.Tile)
    (rate : Fin n → ℚ) (hh : h≤11)
    (each : ∀ b xs, A b → realization k x i h b xs → xs.map Cover.forget=g →
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        Q * ∏ a ∈ owners xs, rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (shapeEventNR k x i h A g) ≤ Q * orderedCost univ rate g.length := by
  let B := fun S (σ : Equiv.Perm (Fin g.length)) (b : Bucket n) =>
    A b ∧ ∃ xs, realization k x i h b xs ∧ xs.map Cover.forget=g ∧
      owners xs=S ∧ keys S σ=xs.map Cover.Mark.key
  apply orderedUnion _ _ _ _ _ B
  · dsimp only [B]
    rintro b ⟨a,xs,e,rfl,none⟩
    have z := menuCodeOfNoReturn e hh none
    obtain ⟨σ,q⟩ := z.2.2
    have u := z.2.1
    rw [List.length_map]
    exact ⟨_,u,σ,a,xs,e,rfl,rfl,q⟩
  intro S hS σ
  by_cases t : ∃ b, B S σ b
  · obtain ⟨b,a,xs,e,v,q,keysEq⟩ := t
    have bound := each b xs a e v
    rw [q] at bound
    refine le_trans ?_ bound
    apply probMono
    rintro c ⟨d,ys,f,l,_,eq⟩
    have same := uniqueMarks (v.trans l.symm) (keysEq.symm.trans eq)
    rw [same]
    exact ⟨d,fun _ hm => (Cover.Band.Trail.after _ f _ hm).1.2.2.2⟩
  have zero : probability (B S σ)=0 := by simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  exact mul_nonneg nonneg (prod_nonneg (fun a _ => pos a))

def bySizeNR (i h m : ℕ) (A : Bucket n → Prop) (b : Bucket n) :=
  A b ∧ ∃ xs, realization k x i h b xs ∧ xs.length=m ∧ repeatedSet xs = ∅

def bySizeR (i h m : ℕ) (A : Bucket n → Prop) (b : Bucket n) :=
  A b ∧ ∃ xs, realization k x i h b xs ∧ xs.length=m ∧ repeatedSet xs ≠ ∅

/-- The end-mark bound where it holds: with no returning key a size-`m` cover is priced at the
full degree `m`, at span 11 and every size. -/
theorem bySizeNoReturn (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop)
    (rate : Fin n → ℚ) (hh : h≤11)
    (each : ∀ b xs, A b → realization k x i h b xs → xs.length=m →
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        Q * ∏ a ∈ owners xs, rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (bySizeNR k x i h m A) ≤
      (templates h m).card * (Q * orderedCost univ rate m) := by
  let s := (templates h m).filter (fun g => g.length=m)
  have nn : 0≤orderedCost univ rate m := by
    unfold orderedCost subsetCost
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => prod_nonneg (fun a _ => pos a)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show s.card ≤ (templates h m).card from card_filter_le ..))
    (mul_nonneg nonneg nn))
  rw [←nsmul_eq_mul,←sum_const]
  apply bucketUnion _ s (shapeEventNR k x i h A)
  · rintro b ⟨a,xs,e,rfl,none⟩
    exact ⟨xs.map Cover.forget,mem_filter.mpr ⟨List.mem_toFinset.mpr (Cover.enumerated e hh),
      List.length_map _⟩,a,xs,e,rfl,none⟩
  intro g hg
  have len := (mem_filter.mp hg).2
  have cost := fixedCodeOfNoReturn k (i:=i) x Q nonneg A g rate hh
    (fun b xs a e r => each b xs a e (by rw [←len,←r,List.length_map])) pos
  rw [len] at cost
  exact cost

theorem bySizeSplit (A : Bucket n → Prop) :
    probability (bySize k x i h m A) ≤
      probability (bySizeNR k x i h m A) + probability (bySizeR k x i h m A) := by
  have u := bucketUnion (bySize k x i h m A) (univ : Finset Bool)
    (fun c => if c then bySizeNR k x i h m A else bySizeR k x i h m A)
    (fun c => if c then probability (bySizeNR k x i h m A) else probability (bySizeR k x i h m A))
    (by
      rintro b ⟨a,xs,e,l⟩
      by_cases z : repeatedSet xs = ∅
      · exact ⟨true,mem_univ _,by rw [if_pos rfl]; exact ⟨a,xs,e,l,z⟩⟩
      · exact ⟨false,mem_univ _,by rw [if_neg (by decide)]; exact ⟨a,xs,e,l,z⟩⟩)
    (by intro c _; cases c <;> simp)
  simpa [Fintype.sum_bool, add_comm] using u

/-- The return part is no worse than the existing trimmed price. -/
theorem bySizeReturn_le (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop) (rate : Fin n → ℚ)
    (each : ∀ b xs, A b → realization k x i 11 b xs → xs.length=m →
      probability (fun b => A b ∧ shape k (Event.path k x) i (LateCount.kept m xs) b) ≤
        Q * ∏ a ∈ owners (LateCount.kept m xs), rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (bySizeR k x i 11 m A) ≤
      (templates 11 m).card * (Q * orderedCost univ rate (m-2)) :=
  le_trans (probMono (fun _ ⟨a,xs,e,l,_⟩ => ⟨a,xs,e,l⟩))
    (LateCount.bySizePruned k x Q nonneg A rate each pos)

/-- **The lift.**  At span 11 the size-`m` cost splits into the no-return part at the full
degree `m` and the return part, which is all that still needs the trim. -/
theorem classEightLift (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop) (rate : Fin n → ℚ)
    (each : ∀ b xs, A b → realization k x i 11 b xs → xs.length=m →
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        Q * ∏ a ∈ owners xs, rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (bySize k x i 11 m A) ≤
      (templates 11 m).card * (Q * orderedCost univ rate m) +
        probability (bySizeR k x i 11 m A) :=
  by
    have u := bySizeSplit k x (i:=i) (h:=11) (m:=m) A
    have v := bySizeNoReturn k x Q nonneg A rate (by norm_num) each pos
    linarith

#print axioms menuCodeOfNoReturn
#print axioms ownersOfReturn
#print axioms fixedCodeOfNoReturn
#print axioms bySizeNoReturn
#print axioms bySizeSplit
#print axioms bySizeReturn_le
#print axioms classEightLift
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
