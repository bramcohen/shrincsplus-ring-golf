import Uniform2754HighSourceTrack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

variable (k : Fin 3) {n i h : ℕ} (x : Ticket)

def classification (hn : 0<n) (hi : i<44) (M : Fin n → Mode i) :
    Incoming k n i x (fun a => track k x i (M a)) := by
  let U := univ.filter (fun a => M a=none)
  let C := univ.filter (fun a => M a=some none)
  have free (a : Fin n) (z : a ∉ U ∪ C) : M a≠none ∧ M a≠some none := by
    simpa [U,C] using z
  refine ⟨U,C,fun a => time (M a),fun a => gap (M a),⟨0,hn⟩,?_,
    fun a => trackOpen k x i hi (M a),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [disjoint_left]
    intro a f g
    have c := (mem_filter.mp f).2
    have u := (mem_filter.mp g).2
    simp_all
  · intro a ha
    rw [(mem_filter.mp ha).2]
    rfl
  · intro a ha y q
    rw [(mem_filter.mp ha).2] at q
    exact q.1 _ le_rfl
  · intro a ha t l _
    rw [(mem_filter.mp ha).2]
    exact trackStable k x i hi (some none) l
  · intro a ha
    obtain ⟨p,r,l,d⟩ := trackValid i (M a) (free a ha).1 (free a ha).2
    exact ⟨p,Nat.le_succ_of_le r,l,d⟩
  · intro a ha
    exact trackSite k x i (M a) (free a ha).1 (free a ha).2
  · intro a ha eq
    have r := (trackValid i (M a) (free a ha).1 (free a ha).2).2.1
    omega
  intro a ha t lo _
  exact trackStable k x i hi _ lo

theorem completeCoverage (a : Bucket n) (e : deepAt i k n a x) :
    ∃ M : Fin n → Mode i, history (fun z => track k x i (M z)) a := by
  choose M hit using trackExists k x i a e
  exact ⟨M,hit⟩

def stage (hn : 0<n) (hi : i<44) (hh : h≤11) :=
  Load.unitCap k * avg (fun y => ∑ M : Fin n → Mode i, (classification k y hn hi M).bill hh)

theorem completeStage (hn : 0<n) (hi : i<44) (hh : h≤11) (last : i+h≤44) :
    occurrenceCost (whole i h) k n ≤ stage k hn hi hh := by
  rw [targetCost,stage]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro y
  apply bucketUnion _ univ (fun M b => whole i h k n b y ∧
    history (fun z => track k y i (M z)) b)
  · intro b e
    obtain ⟨M,u⟩ := completeCoverage k y b e.1
    exact ⟨M,mem_univ _,e,u⟩
  exact fun M _ => (classification k y hn hi M).complete hh last

theorem deepStage (hn : 0<n) (hi : i<44) (hh : h≤11) (last : i+h≤44) :
    occurrenceCost (deepAt i) k n ≤ stage k hn hi hh + occurrenceCost (partialAt i h) k n := by
  rw [partition k n i h]
  exact add_le_add (completeStage k hn hi hh last) le_rfl
#print axioms completeStage
#print axioms deepStage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
