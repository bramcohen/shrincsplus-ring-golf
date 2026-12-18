import Alias29ContactsPairLastScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

def guardCluster (a n t : ℕ) : List Status :=
  let m := min t n
  let v := if t=2 then 1 else 0
  List.replicate (n-m) (fictive a 1) ++ List.replicate (m-v) (fictive a 2) ++
    List.replicate v (fictive a 4)

def offline (w : Window) (q : ℕ) : List Status :=
  List.replicate w.x (fictive 1 1) ++ guardCluster 2 w.y w.ty ++ guardCluster 3 w.z w.tz ++
    List.replicate (q-w.k-w.x-w.y-w.z) (reserveStatus w)

theorem massEq (w : Window) (q : ℕ) (f : Status → ℕ) (h : f .centered = 0) :
    massUnit w q f = ((offline w q).map f).sum := by
  simp only [massUnit,totalView,blockProduct,palette,offline,guardCluster,h,List.sum_replicate,List.map_append,List.map_replicate,List.sum_append,toAdd_mul,toAdd_pow,toAdd_ofAdd,nsmul_eq_mul]
  <;> ring

theorem sizeOffline (w : Window) (q : ℕ) (h : validState w q) :
    (offline w q).length=q-w.k := by
  have a := h.2.1
  have b := h.2.2.1
  have c := h.2.2.2
  unfold within at a b
  simp only [offline,guardCluster,List.length_append,List.length_replicate]
  split_ifs <;> omega

theorem offlineBound (w : Window) (q : ℕ) :
    ∀ s ∈ offline w q, endUnit s ≤ 8 := by
  intro s hs
  simp only [offline,guardCluster,List.mem_append,List.mem_replicate] at hs
  unfold reserveStatus at hs
  skip <;> rcases hs with (((h|((h|h)|h))|((h|h)|h))|h) <;>
    rw [h.2] <;> first | decide | split <;> decide

theorem orderedLimits (L : List Status) (v : ∀ s ∈ L,endUnit s ≤ 8) :
    let x := ((L.map endUnit).sum : ℤ)
    let y := ((L.map (fun s => endUnit s^2)).sum : ℤ)
    x ≤ 8*(L.length:ℤ) ∧ 0 ≤ x^2-y ∧ x^2-y ≤ 64*(L.length:ℤ)*(L.length-1:ℤ) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    obtain ⟨a,b,c⟩ := ih (fun t ht => v t (List.mem_cons_of_mem s ht))
    have d : (endUnit s:ℤ) ≤ 8 := by exact_mod_cast v s (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    have e := mul_le_mul d a (by positivity) (by norm_num)
    constructor
    · omega
    constructor <;> nlinarith [mul_nonneg (Int.natCast_nonneg (endUnit s)) (Int.natCast_nonneg (L.map endUnit).sum)]

theorem pairBounds (w : Window) (q : ℕ) (h : validState w q) :
    0 ≤ pairInteger w q ∧ pairInteger w q ≤ 64*((q-w.k:ℕ):ℤ)*(((q-w.k:ℕ):ℤ)-1) := by
  have y := (orderedLimits _ (offlineBound w q)).2
  rw [sizeOffline w q h] at y
  rw [pairInteger,massEq _ _ _ (by rfl),massEq _ _ _ (by rfl)]
  exact y
#print axioms pairBounds
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
