import Uniform2754HighSourceEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable {n : ℕ}
theorem noLinks (xs : List (Cover.Mark (Fin n))) (len : (owners xs).card=xs.length) :
    links xs=List.range xs.length := by
  let L := xs.map Cover.Mark.key
  have eq : L.reverse.dedup=L.reverse := by
    have h := nameLength xs
    rw [len,names,List.length_reverse] at h
    exact (List.dedup_sublist _).eq_of_length (by simpa only [L,List.length_reverse,List.length_map] using h.symm)
  have w : names xs=L := by
    change L.reverse.dedup.reverse=L
    rw [eq,List.reverse_reverse]
  have nd : L.Nodup := by simpa using List.dedup_eq_self.mp eq
  rw [links,w]
  apply List.ext_getElem
  · simp
  intro j p q
  have g : j<L.length := by simpa [L] using p
  simpa [L] using List.get_idxOf nd ⟨j,g⟩

variable {k : Fin 3} {i h : ℕ} {x : Ticket}

theorem patternRegular (hh : h≤11) (u : Pattern)
    (m : u ∈ (menu k n i h hh x).image code) (short : h≤10 ∨ u.route.length≤11) :
    u.order=List.range u.route.length ∧ u.degree=u.route.length ∧ u.bits=0 ∧
      3≤u.route.length ∧ u.route.length≤n ∧ u.route ∈ templates h u.route.length := by
  obtain ⟨xs,hm,rfl⟩ := mem_image.mp m
  obtain ⟨lo,_,_,_,b,_,e⟩ := menuValid k n i h hh x xs hm
  simp only [code,List.length_map] at short ⊢
  have g := menuCode e hh short
  have len := (mem_powersetCard.mp g.2.1).2
  have empty : repeatedSet xs=∅ := by
    apply eq_empty_of_forall_notMem
    intro a q
    obtain ⟨_,z,d,_⟩ := returnInfo e hh a (mem_filter.mp q).2
    omega
  have limit := card_le_univ (owners xs)
  rw [len,Fintype.card_fin] at limit
  exact ⟨noLinks xs len,len,by simp [extraBits,empty],lo,limit,List.mem_toFinset.mpr g.1⟩

def band (k : Fin 3) (n i j : ℕ) :=
  (n.descFactorial j:ℚ) * perMarker k i^j * sizeFactor j

theorem perNonneg (k : Fin 3) (i : ℕ) : 0≤perMarker k i := by
  have g : 0 ≤ degreeScale k.val (i+1) := le_trans (by norm_num : (0:ℚ)≤1) (le_max_left ..)
  unfold perMarker
  positivity

theorem bandNonneg (k : Fin 3) (n i j : ℕ) : 0≤band k n i j := by
  have r := perNonneg k i
  unfold band sizeFactor
  split <;> positivity

theorem patternBound (n : ℕ) (k : Fin 3) (i : ℕ) (hi : i<44) (x : Ticket) (u : Pattern)
    (degree : u.degree=u.route.length) (bits : u.bits=0) :
    onePattern k x n i u ≤ band k n i u.route.length := by
  have sf : 0 ≤ sizeFactor u.route.length := by unfold sizeFactor;split <;> norm_num
  have sm : 0 ≤ singleMass k x i := sum_nonneg fun _ _ => probNN _
  have g : 0 ≤ degreeScale k.val (i+1) := le_trans (by norm_num : (0:ℚ)≤1) (le_max_left ..)
  have mm : 0 ≤ singleMarked k x i := by
    apply sum_nonneg
    intro m _
    apply mul_nonneg (probNN _)
    unfold singleFee multiplier
    split_ifs <;> positivity
  rw [onePattern,degree,bits,pow_zero,mul_one,band]
  apply mul_le_mul_of_nonneg_right _ sf
  refine mul_le_mul ?_ (pow_le_pow_left₀ mm (totalMarked k x i hi) _) (pow_nonneg mm _) (by positivity)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ sm (totalMass k x i))
#print axioms patternRegular
#print axioms patternBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
