import ReaderSevenSaturation2752

/-! ReaderSevenCore2752.md. Remove all copies incident to a fitting key and repeat. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf Finset
open Short2755.Windows (floorQ)
open _root_.Alias29.U2752 (SignerLog legacy2752 images2752)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (F)
open _root_.Uniform2752.Reader.SourceObservation (gridTag gridObs)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank domain sites)
open ReaderService ReaderService.MarkCapacity
open CappedWriter (programs)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 240000

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (point : PointOwner) (complete : SignerLog.sub.Completeness)

local notation "S" => seededSharedPopulation a Q input desks b₀ d f menu point complete
local notation "T" => seededTags a Q input
local notation "R" => Fin (decoded a Q input).N
local notation "D" => domain a Q
local notation "LiveGrid" => {z : PairGrid (S.P.space (Q - 6)) // S.B.usable z.1}
local notation "family" => seededCopies a Q input b₀ desks
local notation "idx" => sharedGridCopy a Q input b₀ desks d f menu point complete
local notation "leafs" => tagLeaf (seededRecord a Q input) desks
local notation "pg" => machinePrograms images2752
local notation "obs" => fun z : LiveGrid => gridObs (F := F a Q input) T a D Q R S.P S.obsHead z.val

local notation "Key" => T.B × ReaderLeaf.DeskKey
local notation "seven" => fun _ : Key => (7 : Fin 14)
local notation "mass" => launchWeight a Q input b₀ desks d f menu point complete
local notation "I" => SeededMember a Q input × Tp (Q - 6)
local notation "termAt" => terminalSignal a Q input b₀ desks
local notation "coveredBy" => copyCovered a Q input b₀ desks seven
local notation "edgeAt" => copyClause a Q input b₀ desks seven
local notation "countAt" => sevenMissCount a Q input b₀ desks d f menu point complete
local notation "chosen" => sharedSevenTargets a Q input b₀ desks d f menu point complete

def sevenActive : Finset I :=
  univ.filter fun i => 0 < mass i ∧ ¬ termAt i

local notation "activeSet" => sevenActive a Q input b₀ desks d f menu point complete

def sevenExtends (s : Finset I) : Prop :=
  ∀ U, Admissible seven U → ∃ V, Admissible seven V ∧
    ∀ i ∈ activeSet, i ∉ s ∨ coveredBy U i → coveredBy V i

local notation "extendsAt" => sevenExtends a Q input b₀ desks d f menu point complete

def coreWords (s : Finset I) (k : Key) (w : Answer) : Prop :=
  ∃ i ∈ s, edgeAt i (k,w)

local notation "wordsAt" => coreWords a Q input b₀ desks
local notation "withoutKey" => fun (s : Finset I) (k : Key) =>
  s.filter fun i => ¬ ∃ w, edgeAt i (k,w)

theorem seven_remove_key (s : Finset I) (ext : extendsAt s)
    (k : Key) (fits : FitsRow 7 (wordsAt s k)) :
    extendsAt ((withoutKey) s k) := by
  intro U valid
  let W := fun (l : Key) => if l = k then wordsAt s l else U l
  have ok : Admissible seven W := by
    intro l
    by_cases eq : l = k
    · subst l
      simpa only [W, if_pos rfl] using fits
    · simpa only [W, if_neg eq] using valid l
  obtain ⟨V,hv,keeps⟩ := ext W ok
  refine ⟨V,hv,?_⟩
  intro i live h
  apply keeps i live
  by_cases inside : i ∈ s
  · right
    by_cases touches : ∃ w, edgeAt i (k,w)
    · obtain ⟨w,edge⟩ := touches
      refine .inr ⟨k.2,w,edge.2,?_⟩
      have tag : (family i).tag = k.1 := edge.1
      rw [tag]
      change W k w
      rw [show W k = wordsAt s k from if_pos rfl]
      exact ⟨i,inside,edge⟩
    have old := h.resolve_left (fun no => no (mem_filter.mpr ⟨inside,touches⟩))
    rcases old with signalHit | ⟨l,w,edge,keep⟩
    · exact .inl signalHit
    refine .inr ⟨l,w,edge,?_⟩
    have ne : ((family i).tag,l) ≠ k := by
      intro eq
      apply touches
      rw [← eq]
      exact ⟨w,rfl,edge⟩
    simpa only [W, if_neg ne] using keep
  · exact .inl inside

def sevenCore (s : Finset I) : Prop :=
  s ⊆ activeSet ∧ ∀ k w, wordsAt s k w →
    2^256 * physicalCap 7 < ((univ.filter (wordsAt s k)).card : ℚ)

theorem seven_core_exists :
    ∃ s : Finset I, sevenCore a Q input b₀ desks d f menu point complete s ∧ extendsAt s := by
  let possible := fun n : ℕ => ∃ s : Finset I, s ⊆ activeSet ∧ extendsAt s ∧ s.card = n
  have baseCase : ∃ n, possible n := by
    refine ⟨_,activeSet,Subset.rfl,?_,rfl⟩
    intro U valid
    refine ⟨U,valid,?_⟩
    intro i hi h
    exact h.resolve_left (fun no => no hi)
  obtain ⟨s,sub,ext,eq⟩ := Nat.find_spec baseCase
  refine ⟨s,⟨sub,?_⟩,ext⟩
  intro k w witness
  by_contra! fits
  let t := (withoutKey) s k
  have small : t ⊂ s := by
    refine ⟨filter_subset _ _,?_⟩
    intro incl
    obtain ⟨i,hi,edge⟩ := witness
    exact (mem_filter.mp (incl hi)).2 ⟨w,edge⟩
  have nextExt : extendsAt t :=
    seven_remove_key a Q input b₀ desks d f menu point complete s ext k fits
  have opt : Nat.find baseCase ≤ t.card :=
    Nat.find_min' baseCase ⟨t,fun _ h => sub (small.1 h),nextExt,rfl⟩
  exact (not_lt_of_ge (eq.le.trans opt)) (card_lt_card small)

theorem seven_core_bound :
    ∃ s : Finset I, sevenCore a Q input b₀ desks d f menu point complete s ∧
      (∀ i : I, 0 < mass i → ¬ coveredBy chosen i → i ∈ s) ∧
      (countAt chosen : ℚ) ≤ ∑ i ∈ s, mass i := by
  obtain ⟨s,core,ext⟩ := seven_core_exists a Q input b₀ desks d f menu point complete
  obtain ⟨V,hv,keep⟩ :=
    ext chosen (shared_seven_fit a Q input b₀ desks d f menu point complete)
  have inside (i : I) (pos : 0 < mass i) (missed : ¬ coveredBy chosen i) : i ∈ s := by
    by_contra no
    have live : i ∈ activeSet :=
      mem_filter.mpr ⟨mem_univ _,pos,fun signalHit => missed (.inl signalHit)⟩
    refine seven_no_extension a Q input b₀ desks d f menu point complete i pos missed V hv
      ?_ (keep i live (.inl no))
    intro j positive quiet hit
    exact keep j (mem_filter.mpr ⟨mem_univ _,positive,quiet⟩) (.inr hit)
  refine ⟨s,core,inside,?_⟩
  have splitSum : (∑ i ∈ s, mass i) = ∑ i : I, if i ∈ s then mass i else 0 := by
    rw [← sum_filter]
    simp
  rw [count_at_eq, splitSum]
  apply sum_le_sum
  intro i _
  by_cases hit : coveredBy chosen i
  · rw [if_pos hit]
    split
    · unfold launchWeight
      positivity
    · exact le_rfl
  rw [if_neg hit]
  by_cases yes : i ∈ s
  · rw [if_pos yes]
  rw [if_neg yes]
  exact le_of_not_gt fun pos => yes (inside i pos hit)

theorem seven_core_budget_iff (s : Finset I) (sub : s ⊆ activeSet) (ext : extendsAt s)
    (budget : ℚ) :
    (countAt chosen : ℚ) ≤ budget ↔
      ∃ drop : Finset I, drop ⊆ s ∧ (∑ i ∈ drop, mass i) ≤ budget ∧
        ∃ U, Admissible seven U ∧ ∀ i ∈ s, i ∉ drop → coveredBy U i := by
  rw [seven_exception_iff]
  constructor
  · rintro ⟨drop,cap,alloc⟩
    unfold allocationOutside at alloc
    obtain ⟨U,valid,hits⟩ := (allocation_iff _ _).mp alloc
    refine ⟨drop.filter (fun i => i ∈ s),fun _ h => (mem_filter.mp h).2,?_,U,valid,?_⟩
    · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) cap
      intro i _ _
      unfold launchWeight
      positivity
    · intro i hi keep
      have active : 0 < mass i ∧ ¬ termAt i := (mem_filter.mp (sub hi)).2
      have outside : i ∉ drop := fun h => keep (mem_filter.mpr ⟨h,hi⟩)
      obtain ⟨k,w,edge,yes⟩ := hits ⟨i,outside,active⟩
      have tag : (family i).tag = k.1 := edge.1
      refine .inr ⟨k.2,w,edge.2,?_⟩
      rw [tag]
      exact yes
  · rintro ⟨drop,_,cap,U,valid,hits⟩
    obtain ⟨V,fit,keep⟩ := ext U valid
    refine ⟨drop,cap,?_⟩
    unfold allocationOutside
    apply (allocation_iff _ _).mpr
    refine ⟨V,fit,?_⟩
    intro i
    have live : i.val ∈ activeSet := mem_filter.mpr ⟨mem_univ _,i.property.2⟩
    have hit : coveredBy V i.val := by
      apply keep i.val live
      by_cases inside : i.val ∈ s
      · exact .inr (hits i.val inside i.property.1)
      · exact .inl inside
    rcases hit with signalHit | ⟨k,w,edge,yes⟩
    · exact (i.property.2.2 signalHit).elim
    · exact ⟨((family i.val).tag,k),w,⟨rfl,edge⟩,yes⟩

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)

theorem seven_population_of_light_key
    (light : ∀ s : Finset I, s ⊆ activeSet →
      6 * ((Q - 6 : ℕ) : ℚ) * Fintype.card (S.P.space (Q - 6)) < ∑ i ∈ s, mass i →
      ∃ k w, wordsAt s k w ∧ FitsRow 7 (wordsAt s k)) :
    (∑ ω : S.P.space (Q - 6), ∑ x : Fin (2^128), ∑ y : Fin (2^128),
      ind (sevenMiss a Q input b₀ desks d f menu point complete chosen (ω,x,y))) ≤
        ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2^128 * 2^128)) *
          (6 * ((Q - 6 : ℕ) : ℚ) * floorQ^2) := by
  have scale (m n : ℚ) : (m * (2^128 * 2^128)) * (6 * n * floorQ^2) = 6 * n * m := by
    unfold floorQ
    ring
  rw [shared_seven_population_count, scale]
  obtain ⟨s,core,_,bound⟩ := seven_core_bound a Q input b₀ desks d f menu point complete
  refine bound.trans (le_of_not_gt ?_)
  intro heavy
  obtain ⟨k,w,edge,fits⟩ := light s core.1 heavy
  unfold FitsRow at fits
  exact (not_lt_of_ge fits) (core.2 k w edge)

#print axioms seven_core_budget_iff
#print axioms seven_population_of_light_key
#print axioms seven_remove_key
#print axioms seven_core_exists
#print axioms seven_core_bound
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
