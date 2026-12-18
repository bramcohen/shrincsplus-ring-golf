import PrefixMean
import HighPayload
namespace Short2755.Primary.RootGame.PrefixMean
open Grid.Join.CoverageSplit RootPrice ShrincsGolfCandidate.CodeW HighTail
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {S T : Set Choice} {U r d x j : ℕ} (sub : S ⊆ T)
include sub in
theorem send (h : sent U S r d x j) : sent U T r d x j := by
  obtain ⟨t,a,b⟩ := h
  exact ⟨t,sub a,b⟩

include sub in
theorem know (h : Known U S r d x) : Known U T r d x := by
  induction h with
  | seen v =>
    obtain ⟨t,a,b⟩ := v
    exact .seen ⟨t,sub a,b⟩
  | lower hr _ ih => exact .lower hr ih
  | merge hr hd _ ih => exact .merge hr hd (fun b hb no => ih b hb (fun y => no (send sub y)))

include sub in
theorem survives {t : Choice} (h : passes U S t) : passes U T t := by
  refine ⟨fun a b c e => (h.1 a b c e).imp (send sub) (know sub),?_⟩
  intro k hk
  obtain ⟨u,m,y⟩ := h.2 k hk
  exact ⟨u,sub m,y⟩

def full (k : Fin 3) (H : List Choice) : ℚ :=
  umean Choice fun t => if passes (16*2^k.val) {h | h ∈ H} t then 1 else 0

theorem positive (k : Fin 3) (H : List Choice) : 0 ≤ full k H := by
  apply umean_nonneg
  intro t
  split <;> norm_num

theorem empty (k : Fin 3) : full k [] = 0 := by
  refine (umean_congr ?_).trans (umean_const Choice 0)
  intro t
  apply if_neg
  intro h
  obtain ⟨_,m,_⟩ := h.2 0 (by decide)
  exact List.not_mem_nil m

theorem grows (k : Fin 3) {H L : List Choice} (h : H ⊆ L) : full k H ≤ full k L := by
  apply umean_mono
  intro t
  split
  next a => rw [if_pos (survives (show {u | u ∈ H} ⊆ {u | u ∈ L} from fun _ m => h m) a)]
  split <;> norm_num

theorem more (k : Fin 3) (n : ℕ) {H L : List Choice} (h : H ⊆ L) :
    hits (full k) n H ≤ hits (full k) n L := by
  induction n generalizing H L with
  | zero => exact grows k h
  | succ n ih => exact umean_mono fun x => ih (List.cons_subset_cons x h)

theorem increasing (k : Fin 3) : Monotone (fun n => hits (full k) n []) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (umean_const Choice _).symm.le.trans (umean_mono fun x =>
    more k n (show [] ⊆ [x] by simp))
#print axioms increasing
end
end Short2755.Primary.RootGame.PrefixMean
