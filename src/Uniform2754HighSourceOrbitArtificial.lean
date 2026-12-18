import Uniform2754HighSourceOrbitForce
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option linter.constructorNameAsVariable false

structure Seeded (p : Ticket → Path) (w : Path) (t : ℕ) : Prop where
  early : t ≤ 8
  initial : ∀ x,(p x).site t=w.site t
  later : ∀ x j,t ≤ j → j<46 → (p x).dir j=Event.turn x j
variable {p : Ticket → Path} {w : Path} {t : ℕ} (h : Seeded p w t)
def centered (p : Ticket → Path) (w : Path) (x : Ticket) := (p x).site 8=w.site 8

include h in
theorem suffixRead {a n : ℕ} (lo : t≤a) (hi : a+n≤46) (x : Ticket) :
    read (p x) a n=read (Event.path 0 x) a n := by
  funext i
  exact h.later x _ (by omega : t≤a+i.val) (by omega)

include h in
theorem start {a u n : ℕ} (lo : t≤u) (hi : u≤a) (upper : a≤46) (x : Ticket) (b : Bits n) :
    (p (Wide.replace x a b)).site u=(p x).site u := by
  induction u,lo using Nat.le_induction with
  | base => rw [h.initial,h.initial]
  | succ u l ih =>
    rw [Path.follows,Path.follows,ih (by omega),h.later _ u l (by omega),
      h.later x u l (by omega),Wide.before x a b (by omega : u<a) (by omega)]

include h in
theorem centeredCount :
    (univ.filter (centered p w)).card * 2^(8-t)=Fintype.card Ticket := by
  have le := h.early
  have stop : t+(8-t)=8 := Nat.add_sub_of_le le
  have hi : t+(8-t)≤46 := by omega
  have up := pathCount p (a:=t) (n:=8-t) (start h le_rfl le_rfl (by omega))
    (suffixRead h le_rfl hi) hi (by omega) (w.site 8) (fun _ => True)
    (fun _ _ _ => trivial)
  rw [stop] at up
  simp only [true_and,filter_true,card_univ] at up
  have eq : univ.filter (centered p w) = univ.filter (fun x => (p x).site 8=w.site 8) := by
    ext x
    simp only [mem_filter,centered]
  rw [eq]
  refine le_antisymm ?_ ?_
  · exact up
  let u := read w t (8-t)
  rw [←bitCount (8-t),←card_univ (α:=Bits (8-t)),←card_product,←card_univ (α:=Ticket)]
  apply card_le_card_of_injOn (fun z => (Wide.replace z t u,read (Event.path 0 z) t (8-t)))
  · intro z _
    simp only [mem_coe,mem_product,mem_filter,mem_univ,true_and,and_true]
    apply Fin.ext
    have matchSite : ((p (Wide.replace z t u)).site (t+(8-t))).val = (w.site (t+(8-t))).val := by
      rw [position,position,h.initial,suffixRead h le_rfl hi,Wide.extract _ z t u hi]
    rw [stop] at matchSite
    exact matchSite
  intro x _ y _ e
  obtain ⟨r,b⟩ := Prod.mk.inj e
  apply Wide.draw.injective
  have q := congrArg Wide.draw r
  simp only [Wide.replace,Equiv.apply_symm_apply,Prod.mk.injEq] at q
  refine Prod.ext q.1 (Prod.ext ?_ q.2.2)
  funext j
  by_cases z : t≤j.val ∧ j.val<t+(8-t)
  · have c := congrFun b ⟨j.val-t,by omega⟩
    simp only [read,Nat.add_sub_of_le z.1] at c
    exact c
  simpa only [dif_neg z] using congrFun q.2.1 j

theorem realSeed (k : Fin 3) (y : Ticket) (i : Fin 46) (early : i.val<8) (cut : ℕ) :
    Seeded (fun x => Event.path k (refillTail i cut y x)) (Event.path k y) (i.val+1) := by
  refine ⟨early,?_,?_⟩
  · intro x
    rw [Path.follows,Path.follows,knownSite k (preservedTail i cut y x) i.val le_rfl]
    exact congrArg _ (edge i cut y x)
  intro x j l u
  exact (forcedTail i cut y x).1 ⟨j,u⟩ l
#print axioms centeredCount
#print axioms realSeed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
