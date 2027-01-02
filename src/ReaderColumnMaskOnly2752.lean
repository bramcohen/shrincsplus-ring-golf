import Uniform2752NoncePinnedRoom

/-! R.14.1. See ReaderColumnMaskLean2752.md and ReaderColumnMaskOnly2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf
open Physical (Slot)
open Uniform2754.Calls.Wire (Ring)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

namespace Supplier.Cache
variable (c : Cache) (one' : Slot → Lab → BitVec 256)
    (two' : Slot → Slot → Lab → Lab → BitVec 256)

def reread : Cache := {c with readOne := one', readPair := two'}

theorem one_indices (s : Slot) : (c.one s).map Prod.fst = c.unary s := by
  simp [one, List.map_map, Function.comp_def]

theorem pair_indices (s t : Slot) :
    (c.pair s t).map (fun x => (x.1,x.2.1)) =
      if (c.selected s).isSome ∧ (c.selected t).isSome then c.binary s t else [] := by
  unfold pair
  split <;> simp [List.map_map, Function.comp_def]

theorem single_sources (s : Slot) :
    (c.examined.singles s).map Prod.fst =
      (c.unary s).map (fun i => [c.source s i]) := by
  change ((c.one s).map (fun x => ([c.source s x.1],x.2))).map Prod.fst = _
  rw [← c.one_indices s, List.map_map, List.map_map] <;> rfl

theorem pair_sources (s t : Slot) :
    (c.examined.pairs s t).map Prod.fst =
      (if (c.selected s).isSome ∧ (c.selected t).isSome then c.binary s t else []).map
        (fun x => [c.source s x.1,c.source t x.2]) := by
  change ((c.pair s t).map (fun x => ([c.source s x.1,c.source t x.2.1],x.2.2))).map Prod.fst = _
  rw [← c.pair_indices s t, List.map_map, List.map_map] <;> rfl

theorem candidate_sources (r : Ring) :
    ((c.examined.data c.active).cands r).map Prod.fst =
      (((c.reread one' two').examined.data c.active).cands r).map Prod.fst := by
  cases hk : Physical.kind c.active r <;>
    simp only [Physical.Examined.data, Physical.middleData, Physical.Examined.raw, hk,
      single_sources, pair_sources] <;> rfl

private theorem presc_sources (m : MData Var) (r : Ring) :
    m.Presc r ↔ ∃ xs ∈ (m.cands r).map Prod.fst, xs.map m.srcVal = m.ops r := by
  constructor
  · rintro ⟨x,hx,hit⟩
    exact ⟨x.1,List.mem_map.mpr ⟨x,hx,rfl⟩,hit⟩
  · rintro ⟨xs,hxs,hit⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hxs
    exact ⟨x,hx,hit⟩

theorem reread_presc (h g : Hash) :
    (middle h (c.examined.data c.active)).Presc =
      (middle g ((c.reread one' two').examined.data c.active)).Presc := by
  rw [Freedom.paintPresc, Freedom.paintPresc]
  funext r
  apply propext
  rw [presc_sources, presc_sources, candidate_sources c one' two' r]
  <;> rfl

#print axioms reread_presc
end Supplier.Cache

namespace SignedRow.AllRow
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2754.Images
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open _root_.Alias29.Contest (extend)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
variable {D : Finset Query} (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (hb : Bank.book ⊆ D)

/-- No equality between the reply functions is needed. -/
theorem mask_reads (x y : PointOwner) (b : Menu Supplier.Var)
    (raw : RawTable) (sk : SecretKey) (u : Tables D) :
    mask input hb raw x b sk u =
      mask input hb raw {x with one := y.one, two := y.two} b sk u := by
  let h := extend D ∅ u
  let a := menu input hb raw x b h
  let e := menu input hb raw {x with one := y.one, two := y.two} b h
  have mp : (a.M h).Presc = (e.M h).Presc :=
    ((PointOwner.offers input x raw h).requests h).reread_presc y.one y.two h h
  have pr : Freedom.project (a.four x.seed h) = Freedom.project (e.four x.seed h) := by
    funext k
    fin_cases k
    · rfl
    · change (⟨Ring,(a.M h).decode,(a.M h).Presc⟩ : Freedom.Column) =
        ⟨Ring,(e.M h).decode,(e.M h).Presc⟩
      rw [mp] <;> rfl
    · rfl
    · rfl
  have eq : freeP (a.four x.seed h) (a.layer x.seed h) sk =
      freeP (e.four x.seed h) (e.layer x.seed h) sk := by
    unfold freeP N0
    rw [Freedom.N1_eq pr] <;> rfl
  exact congrArg (fun s : Finset Query => fun q : ↥D => q.val ∈ s) eq

theorem mask_fields {x y : PointOwner} {b c : Menu Supplier.Var}
    (s : x.seed = y.seed)
    (recEq : b.recorded = c.recorded) (exam : b.examined = c.examined)
    (keep : b.keep = c.keep) (fixed : b.fixed = c.fixed)
    (r : RawTable) (sk : SecretKey) (u : Tables D) :
    mask input hb r x b sk u = mask input hb r y c sk u :=
  (mask_reads input hb x y b r sk u).trans
    (mask_congr input hb (x := {x with one := y.one, two := y.two}) (y := y) s rfl rfl recEq exam keep fixed r sk u)

#print axioms mask_fields
end SignedRow.AllRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DirectColumn

open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open _root_.Alias29.U2754.Images (request Address RawTable install select scatter untouched)
open _root_.Alias29.Images.FieldTree (packHdr0)
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.ConcreteKernel (DecodedKernel liftedMemberTab2752 liftedPerm2752_raw)
open _root_.Uniform2752.Reader.ConcreteKernel.Marginal (Flat)
open SignedRow
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open _root_.Uniform2752.Reader.ConcreteKernel (liftedMove2752 liftedMove2752_coin)
variable {D : Finset Query} {J Z : Type} [Fintype Z] [DecidableEq J]
    (T : Tags J Z) (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    {B Y : Type} [Fintype B] [Fintype Y]
    {ker : B → Tables D → SeedWords × SaltWords × Y → ℚ} (dk : DecodedKernel ker)
    (flat : Flat ker)
variable (base : FixedTickets T a (Tp (min 4 (Q - 2))) → B)
    (sites : ∀ k b, request (installationSeed k) b ∈ D)
variable (F : J → Failures)
    (fresh : Rows T a D (Fin dk.N) → Bool)
    (same : ∀ b l,
      Fintype.card {e : Rows T a D (Fin dk.N) //
        rowBase T a D (Fin dk.N) e = b ∧ oldEligible F T a D (Fin dk.N) e = l} =
      Fintype.card {e : Rows T a D (Fin dk.N) //
        rowBase T a D (Fin dk.N) e = b ∧ fresh e = l})

open Uniform2754.Compiler
open _root_.Alias29.U2754.Images
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
variable (input : ShrincsGolf.Input legacy2752.sizes .sign) (hb : Bank.book ⊆ D)
    (X : PointOwner) (b : Menu Supplier.Var)
    (d : DirectData (Member F T a D ((Tp (min 4 (Q - 2))) × Fin dk.N))) (f : OwnerInputs (Member F T a D ((Tp (min 4 (Q - 2))) × Fin dk.N)))

structure MaskFields : Prop where
  words : ∀ u, movedLabel T a Q dk base F fresh same u = ((d.row u).seed,(d.row u).signing.salt)
  recorded : ∀ u, b.recorded = (d.row u).input.recorded
  examined : ∀ u, b.examined = (d.row u).input.examined
  keep : ∀ u, b.keep = (d.row u).input.keep
  fixed : ∀ u, b.fixed = (d.row u).input.fixed

include flat X in
theorem orderedMaskColumnLaw (pin : MaskFields T a Q dk base F fresh same b d) :
    letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
    Nonempty (ColumnLaw (directPlan hb Q sites (orderedData d (offerInputs input f)))
      (coinAt T a D _) (originalAt T a D _ installationSeed sites)) := by
  letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
  let O := orderedData d (offerInputs input f)
  let M := fun (i j : Half) (t : FixedTickets T a (Tp (min 4 (Q - 2)))) (v : Words) =>
    AllRow.mask input hb t.2.1.1 { X with seed := v.1 } b (key i j)
  refine liftedColumnLaw T a Q dk flat base sites M
    (fun i j t v h z => AllRow.stable input hb t.2.1.1 { X with seed := v.1 }
      b (key i j) (sites (key i j)) h z)
    (fun i j t v => AllRow.safe input hb t.2.1.1 { X with seed := v.1 } b (key i j))
    F fresh same (directPlan hb Q sites O) ?_ ?_
  · intro i j u e
    have r : e.2.1.1 = u.val.2.1.1 :=
      liftedPerm2752_raw F T a D Q (Fin dk.N) fresh same u.val
    change AllRow.mask input hb e.2.1.1
      { X with seed := (movedLabel T a Q dk base F fresh same u).1 } b
      (key i j) (MemberTab.tab u) = _
    rw [r,pin.words]
    refine Eq.trans ?_ (AllRow.memberMask input d f hb Q sites u i j)
    exact AllRow.mask_fields input hb
      (x := {X with seed := (d.row u).seed}) (y := pointAt d f u)
      (b := b) (c := (d.row u).input) rfl
      (pin.recorded u) (pin.examined u) (pin.keep u) (pin.fixed u) _ _ _
  · intro i j u q off e
    have r : e.2.1.1 = u.val.2.1.1 :=
      liftedPerm2752_raw F T a D Q (Fin dk.N) fresh same u.val
    change physical (key i j) (sites (key i j)) e.2.1.1
      (joinWords (movedLabel T a Q dk base F fresh same u)) (MemberTab.tab u) q = _
    rw [r,pin.words]
    exact AllRow.memberFixed O hb Q sites u i j q off


include flat X in
theorem winnerMaskColumnLaw (pin : MaskFields T a Q dk base F fresh same b d) :
    letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
    Nonempty (ColumnLaw (directPlan hb Q sites (winnerOrdered input d f hb Q))
      (coinAt T a D _) (originalAt T a D _ installationSeed sites)) := by
  letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
  obtain ⟨L⟩ := orderedMaskColumnLaw T a Q dk flat base sites F fresh same input hb X b d f pin
  exact ⟨winnerColumnLaw input d f hb Q sites L⟩

include flat X in
theorem concrete_columnLaw_memberReads :
    letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
    let d' := pinData T a Q dk base F fresh same b d
    Nonempty (ColumnLaw (directPlan hb Q sites (winnerOrdered input d' f hb Q))
      (coinAt T a D _) (originalAt T a D _ installationSeed sites)) := by
  letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
  let d' := pinData T a Q dk base F fresh same b d
  exact winnerMaskColumnLaw T a Q dk flat base sites F fresh same input hb X b d' f
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

#print axioms orderedMaskColumnLaw
#print axioms winnerMaskColumnLaw
#print axioms concrete_columnLaw_memberReads
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
