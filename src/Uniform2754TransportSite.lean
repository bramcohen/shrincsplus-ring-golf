import Uniform2754Transport
namespace Uniform2754.Menu.Transport
open Finset
variable {A : Type} [DecidableEq A]
structure Chain (A : Type) where
 first : A → Label
 step : ℕ → Label → Label
namespace Chain
variable (t : Chain A)
def applySteps : ℕ → A → Label
 | 0, i => t.first i
 | n+1, i => t.step (6-n) (applySteps n i)
def atDegree (d : ℕ) (i : A) := t.applySteps (7-d) i
omit [DecidableEq A] in
theorem chain (d : ℕ) (hd : d < 7) (i : A) :
  t.atDegree d i = t.step d (t.atDegree (d+1) i) := by
 unfold atDegree
 rw [show 7-d=7-(d+1)+1 by omega,applySteps,show 6-(7-(d+1))=d by omega]
def scan (acc : List Label) : List A → Bool
 | [] => true
 | i :: xs => if t.atDegree 0 i ∈ acc then false else scan (t.atDegree 0 i :: acc) xs
omit [DecidableEq A] in
theorem scan_iff (xs : List A) (acc : List Label) (ha : acc.Nodup) :
  t.scan acc xs = true ↔ (acc.reverse ++ xs.map (t.atDegree 0)).Nodup := by
 induction xs generalizing acc with
 | nil => simp [scan,ha]
 | cons i xs ih =>
   rw [scan]
   by_cases h : t.atDegree 0 i ∈ acc
   · simp only [if_pos h,List.map_cons,List.nodup_append']
     exact iff_of_false (by decide) (fun q => q.2.2 (List.mem_reverse.mpr h) (by simp))
   · rw [if_neg h,ih _ (List.nodup_cons.mpr ⟨h,ha⟩)]
     simp
def site (xs : List A) (i : A) (hi : i ∈ xs) (ok : t.scan [] xs = true) : Site A Label where
 seen := xs.toFinset
 selected := i
 mem := by simpa using hi
 val := t.atDegree
 step := t.step
 chain d hd j _ := t.chain d hd j
 clean := by
  have nd : (xs.map (t.atDegree 0)).Nodup := by simpa using (t.scan_iff xs [] (by simp)).mp ok
  intro j hj k hk
  exact List.inj_on_of_nodup_map nd (List.mem_toFinset.mp hj) (List.mem_toFinset.mp hk)
end Chain
#print axioms Chain.site
end Uniform2754.Menu.Transport
