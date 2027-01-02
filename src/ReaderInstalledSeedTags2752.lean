import ReaderInstalledSeedEvent2752
import Uniform2752CertificateReader

/-! The installed reader selector and proposal retain the decoded seed.
See ReaderPosteriorSeedEvent2752. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open Finset ShrincsGolf
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Uniform2752.Reader.Prep (Draw Leaves)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves forwardLeaves_pos)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (C F tg installedFresh)
open _root_.Uniform2752.Reuse.Mask.LogRows (decisions)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab FibTab start)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open DirectColumn (SeedWords)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

private def seedDraw : Draw where
  I := SeedWords
  wt _ := (Fintype.card SeedWords : ℚ)⁻¹
  pos _ := by positivity
  total := by
    simp only [sum_const, nsmul_eq_mul, card_univ]
    exact mul_inv_cancel₀ (by positivity)

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)

def seededSelector
    (l : (forwardLeaves (domain a Q) (bank a Q) (C a Q input)).2.2.LiveLeaf
      (fun k => usable (F a Q input k))) : Draw :=
  let key := (forwardLeaves (domain a Q) (bank a Q) (C a Q input)).2.2.key l.val
  prodDraw (prodDraw (Draw.support (coinSample a).law)
    (sfDraw (targetDecoder a Q input key.1 key.2.2))) seedDraw

abbrev seededTags := (tg a Q input (seededSelector a Q input)).T

abbrev SeededRows :=
  Rows (seededTags a Q input) a (domain a Q) (Fin (decoded a Q input).N)

variable (e : SeededRows a Q input)

def rowValue : Payload :=
  (decoded a Q input).dec e.2.1.1 e.2.2.1 e.2.2.2.2

def rowShifted : Tables (domain a Q) :=
  normalizedShift a Q e.2.1.1 (rowValue a Q input e).1 e.2.2.1

def rowSpliced : Tables (domain a Q) :=
  spliceMsg (rowShifted a Q input e) (rowValue a Q input e).2.2.2.1

abbrev rowFresh : Bool := installedFresh (input := input) (sel := seededSelector a Q input) e

def obsHead : Starts × DigTab :=
  (fun m => start ((rowValue a Q input e).2.1 m),
   fun rm => targetDecoder a Q input e.2.1.1 (rowShifted a Q input e) (observedWords a Q e.2.2.1 rm))

theorem targetDecoder_splice (raw : RawTable) (h : Tables (domain a Q))
    (dummy : ↥msgCoordinates → BitVec 256) :
    targetDecoder a Q input raw (spliceMsg h dummy) = targetDecoder a Q input raw h := by
  simp only [targetDecoder, normalizedCarry_splice, paidDecisions_spliceMsg]

private theorem row_mass_pos :
    0 < kernel a Q input e.2.1.1 e.2.2.1 (rowValue a Q input e) := by
  let dk := decoded a Q input
  let x := rowValue a Q input e
  have positive : (0 : ℚ) < Fintype.card {j : Fin dk.N //
      dk.dec e.2.1.1 e.2.2.1 j = x} := by
    letI : Nonempty {j : Fin dk.N // dk.dec e.2.1.1 e.2.2.1 j = x} := ⟨⟨e.2.2.2.2, rfl⟩⟩
    positivity
  rw [dk.count] at positive
  exact pos_of_mul_pos_left positive (by positivity)

theorem row_live_fiber (on : rowFresh a Q input e = true) :
    ∃ fib : FibTab, (rowValue a Q input e).2.2.2.2 = some fib ∧
      0 < sfWeight (targetDecoder a Q input e.2.1.1 (rowShifted a Q input e)) fib := by
  rw [rowShifted, targetDecoder_normalizedShift]
  exact posteriorProductWt_live_fiber _ _ _ _ on (row_mass_pos a Q input e)

private theorem coinTicket_pos (c : Tickets (coinSample a).law.wt) :
    0 < (coinSample a).law.wt c.1 := by
  have count : (0 : ℚ) < copies (coinSample a).law.wt c.1 := by
    exact_mod_cast Nat.zero_lt_of_lt c.2.isLt
  rw [copies_cast _ (coinSample a).law.pos] at count
  exact pos_of_mul_pos_right count (by positivity)

def rowTag (fib : FibTab) (on : rowFresh a Q input e = true)
    (atFiber : (rowValue a Q input e).2.2.2.2 = some fib) : (seededTags a Q input).B := by
  let L := (forwardLeaves (domain a Q) (bank a Q) (C a Q input)).2.2
  let z : (forwardLeaves (domain a Q) (bank a Q) (C a Q input)).1 :=
    ⟨(e.2.1.1, (rowValue a Q input e).2.2.1), (), rowSpliced a Q input e⟩
  have usableAt : usable (F a Q input (L.key z)) := by
    change usable (decisions (bank a Q) (C a Q input) (rowSpliced a Q input e))
    rw [rowSpliced, paidDecisions_spliceMsg]
    exact of_decide_eq_true on
  have massAt : 0 < L.mass (L.key z) := by
    unfold Leaves.mass
    exact Finset.sum_pos (fun i _ => forwardLeaves_pos (domain a Q) (bank a Q) (C a Q input) i)
      ⟨z, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let live : L.LiveLeaf (fun key => usable (F a Q input key)) := ⟨z, ⟨usableAt, massAt⟩⟩
  have fiberPos : 0 < sfWeight (targetDecoder a Q input e.2.1.1 (rowSpliced a Q input e)) fib := by
    rw [rowSpliced, targetDecoder_splice]
    obtain ⟨f, atF, positive⟩ := row_live_fiber a Q input e on
    rw [atFiber] at atF
    rw [Option.some.inj atF]
    exact positive
  exact ⟨live, (⟨e.2.2.2.1.1, coinTicket_pos a e.2.2.2.1⟩, ⟨fib, fiberPos⟩),
    (rowValue a Q input e).1⟩

def proposal : Option (seededTags a Q input).B :=
  if on : rowFresh a Q input e = true then
    match atFiber : (rowValue a Q input e).2.2.2.2 with
    | some fib => some (rowTag a Q input e fib on atFiber)
    | none => none
  else none

theorem proposal_of_fiber (fib : FibTab) (on : rowFresh a Q input e = true)
    (atFiber : (rowValue a Q input e).2.2.2.2 = some fib) :
    proposal a Q input e = some (rowTag a Q input e fib on atFiber) := by
  simp [proposal, on, atFiber]

theorem proposal_eq_none (off : rowFresh a Q input e = false) :
    proposal a Q input e = none := by
  simp [proposal, off]

structure TagData where
  raw : RawTable
  sk : SecretKey
  target : Tables (domain a Q)
  coin : (coinSample a).I
  fiber : FibTab
  seed : SeedWords

def tagData (b : (seededTags a Q input).B) : TagData a Q :=
  ⟨b.1.val.1.1, b.1.val.1.2, b.1.val.2.2, b.2.1.1.1, b.2.1.2.1, b.2.2⟩

theorem tagData_injective : Function.Injective (tagData a Q input) := by
  rintro ⟨⟨⟨⟨raw, sk⟩, ⟨⟨⟩, h⟩⟩, _⟩, ⟨⟨⟨coin, _⟩, ⟨fib, _⟩⟩, seed⟩⟩
    ⟨⟨⟨⟨raw', sk'⟩, ⟨⟨⟩, h'⟩⟩, _⟩, ⟨⟨⟨coin', _⟩, ⟨fib', _⟩⟩, seed'⟩⟩ eq
  change TagData.mk raw sk h coin fib seed = TagData.mk raw' sk' h' coin' fib' seed' at eq
  simp only [TagData.mk.injEq] at eq
  rcases eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

theorem rowTag_data (fib : FibTab) (on : rowFresh a Q input e = true)
    (atFiber : (rowValue a Q input e).2.2.2.2 = some fib) :
    tagData a Q input (rowTag a Q input e fib on atFiber) =
      ⟨e.2.1.1, (rowValue a Q input e).2.2.1, rowSpliced a Q input e,
        e.2.2.2.1.1, fib, (rowValue a Q input e).1⟩ := rfl

theorem tagData_live (b : (seededTags a Q input).B) :
    usable (decisions (bank a Q) (C a Q input) (tagData a Q input b).target) :=
  ((seededTags a Q input).tag_live b).1

theorem rowFresh_of_table (b : (seededTags a Q input).B)
    (table : rowSpliced a Q input e = (tagData a Q input b).target) :
    rowFresh a Q input e = true := by
  have good := tagData_live a Q input b
  rw [← table, rowSpliced, paidDecisions_spliceMsg] at good
  exact decide_eq_true good

def TagEvent (b : (seededTags a Q input).B) : Prop :=
  let x := rowValue a Q input e
  let key := tagData a Q input b
  e.2.1.1 = key.raw ∧ x.2.2.1 = key.sk ∧ rowSpliced a Q input e = key.target ∧
    e.2.2.2.1.1 = key.coin ∧ x.2.2.2.2 = some key.fiber ∧ x.1 = key.seed

theorem proposal_eq_some_iff (b : (seededTags a Q input).B) :
    proposal a Q input e = some b ↔ TagEvent a Q input e b := by
  constructor
  · intro selected
    by_cases on : rowFresh a Q input e = true
    · obtain ⟨fib, atFiber, _⟩ := row_live_fiber a Q input e on
      rw [proposal_of_fiber a Q input e fib on atFiber] at selected
      have eq := congrArg (tagData a Q input) (Option.some.inj selected)
      rw [rowTag_data] at eq
      exact ⟨congrArg TagData.raw eq, congrArg TagData.sk eq, congrArg TagData.target eq,
        congrArg TagData.coin eq, atFiber.trans (congrArg (fun t => some t.fiber) eq),
        congrArg TagData.seed eq⟩
    · simp [proposal, on] at selected
  · rintro ⟨raw, sk, table, coin, fiber, seed⟩
    let key := tagData a Q input b
    have on := rowFresh_of_table a Q input e b table
    rw [proposal_of_fiber a Q input e key.fiber on fiber]
    apply congrArg some
    apply tagData_injective a Q input
    rw [rowTag_data]
    change TagData.mk _ _ _ _ _ _ =
      TagData.mk key.raw key.sk key.target key.coin key.fiber key.seed
    simp only [TagData.mk.injEq]
    exact ⟨raw, sk, table, coin, rfl, seed⟩

theorem obsHead_eq_iff (b : (seededTags a Q input).B) (tag : TagEvent a Q input e b)
    (r : Starts) (obs : DigTab) :
    let key := tagData a Q input b
    obsHead a Q input e = (r, obs) ↔
      (fun m => start ((rowValue a Q input e).2.1 m)) = r ∧
      (fun rm => targetDecoder a Q input key.raw key.target (observedWords a Q e.2.2.1 rm)) = obs := by
  let key := tagData a Q input b
  obtain ⟨raw, _, table, _, _, _⟩ := tag
  have decoderEq : targetDecoder a Q input e.2.1.1 (rowShifted a Q input e) =
      targetDecoder a Q input key.raw key.target := by
    rw [← targetDecoder_splice a Q input e.2.1.1 (rowShifted a Q input e)
      (rowValue a Q input e).2.2.2.1]
    change targetDecoder a Q input e.2.1.1 (rowSpliced a Q input e) = _
    rw [table, raw]
  simp only [obsHead, Prod.mk.injEq, decoderEq]

theorem tagData_observed_word (b : (seededTags a Q input).B)
    (selected : proposal a Q input e = some b) (rm : Salt × Message) :
    (tagData a Q input b).fiber (rm, (obsHead a Q input e).2 rm) = observedWords a Q e.2.2.1 rm := by
  let x := rowValue a Q input e
  let words := observedWords a Q e.2.2.1
  let dec := rowDecoder a Q input e.2.1.1 e.2.2.1
  let U := fun s => decide (usable (rowDecisions a Q input e.2.1.1 e.2.2.1 s))
  obtain ⟨_, _, table, _, atFiber, _⟩ := (proposal_eq_some_iff a Q input e b).mp selected
  have live := rowFresh_of_table a Q input e b table
  have positive : 0 < posteriorWt (dec x.1) words (tagData a Q input b).fiber :=
    posteriorProductWt_fiber_pos U dec words x _ live atFiber (row_mass_pos a Q input e)
  change (tagData a Q input b).fiber (rm,
    targetDecoder a Q input e.2.1.1 (rowShifted a Q input e) (words rm)) = words rm
  rw [rowShifted, targetDecoder_normalizedShift]
  exact posteriorWt_observed_word (dec x.1) words _ rm positive

#print axioms tagData_observed_word
#print axioms seededSelector
#print axioms targetDecoder_splice
#print axioms proposal_of_fiber
#print axioms proposal_eq_none
#print axioms tagData_injective
#print axioms rowTag_data
#print axioms tagData_live
#print axioms rowFresh_of_table
#print axioms row_live_fiber
#print axioms rowTag
#print axioms proposal_eq_some_iff
#print axioms obsHead_eq_iff
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
