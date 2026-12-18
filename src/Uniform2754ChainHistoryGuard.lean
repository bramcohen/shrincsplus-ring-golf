import Uniform2754ChainHistoryTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
open Contacts Finset PhysicalRanks DeltaReturn
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

def tightEdge : Kind → ℕ
  | .fresh => 8
  | .older => 2
  | .free => 1
  | _ => 0

-- At the guard, age two cannot reach any supported site.
def edgeCap (age i rad : ℕ) :=
  if age ≤ 2 then 0 else if age = 3 then
    if i = 3 ∧ rad = 1 then 0 else 2^i
  else 1

theorem compress {age i rad : ℕ} (hi : i<4) (hr : rad=1 ∨ rad=2) :
    edgeCap age i rad ≤ tightEdge (ageKind age i rad) := by
  interval_cases i <;> rcases hr with rfl|rfl <;>
    norm_num [ageKind,blocks,edgeCap] <;> split_ifs <;> norm_num [tightEdge] <;> omega

theorem supportCost {a w : Path} {s i rad n age : ℕ}
    (old : Released a w s rad) (r : rad=1 ∨ rad=2)
    (supp : Support (((a.site (s+n)).val:ℤ)-(w.site (s+n)).val))
    (hi : i < 4) (elapsed : i+1+n=4*age) :
    ceiling (2^n)*2048 ≤ edgeCap age i rad * 2^n := by
  have h := ageOuterGuard old supp
  have l := h.2.1 (by omega)
  have m := h.2.2
  apply byAge l
  all_goals interval_cases i <;> unfold edgeCap <;> split_ifs <;> norm_num <;> first | omega | simp_all

variable {X : Type} {u : ℕ} {p : X → Path} {id : X → Fin u} {w : Path}
  {S T : Finset X} {M : ℚ} {g : Status}

theorem physicalCap {a i rad : ℕ} (hu : Width u) (hw : (w.site 0).val < u)
    (old : History p id w S 11 M (.released a i rad true)) (hr : rad=1 ∨ rad=2)
    (sub : T ⊆ S) (r : Site)
    (supp : Support ((r.val:ℤ)-(w.site 44).val))
    (same : ∀ x ∈ T, (p x).site 44 = r) :
    (T.card:ℚ) ≤ M*((edgeCap (11-a) i rad:ℚ)/2048) := by
  have nz := (Nat.cast_nonneg S.card).trans (totalHistory hu hw old)
  rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp only [card_empty,Nat.cast_zero]; positivity
  obtain ⟨sp,t,j,o,release,l⟩ := old.2
  have ss : Sparse p blank S (4*a+i+1) M := by simpa [prepaid] using sp
  let d := 4*a+i+1
  have gap : 4*a+i+1+(44-d)=44 := by unfold d;omega
  let F := fiber ((p x).site d).val (44-d) r.val
  have k := tailCount ss sub (fun y => read (p y) d (44-d)) F (by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have q := position (p y) (4*a+i+1) (44-d)
    rw [gap,same y hy,l y (sub hy) x (sub hx)] at q
    exact q.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
  rw [←same x hx,←gap] at supp
  have c := supportCost (release x (sub hx)) hr supp j (age:=11-a) (by omega)
  have f : (F.card:ℚ)*2048 ≤ (edgeCap (11-a) i rad : ℚ)*2^(44-d) := by
    exact_mod_cast (Nat.mul_le_mul_right 2048 (show F.card ≤ _ from fiberCap ..)).trans c
  refine le_of_mul_le_mul_right (k.trans ?_) (show (0:ℚ) < 2^(44-d) by positivity)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left f nz]

theorem tightLaw (hu : Width u) (hw : (w.site 0).val < u)
    (old : History p id w S 11 M g) (og : ordinary g) :
    Bounds (w.site 44) (distribution p S M (w.site 44))
      (targetMass (kind 11 g)) (tightEdge (kind 11 g)/2048) := by
  have a := (terminalLaw hu hw old).1
  refine ⟨a.pos,a.total,a.center.trans (center_eq _).le,?_,?_⟩
  · intro r h
    cases g with
    | centered | pending =>
      refine (a.other r h).trans ?_
      norm_num [Status.guardRate,kind,tightEdge]
    | released b i rad tag =>
      obtain ⟨e,rfl⟩ := og
      have ne : r ≠ w.site 44+1 := by intro eq;subst r;exact (regionEnd _).2 h
      rw [distribution,if_neg ne,add_zero]
      by_cases z : M=0
      · rw [z,div_zero];positivity
      have nz := (Nat.cast_nonneg S.card).trans (totalHistory hu hw old)
      apply (div_le_iff₀ (lt_of_le_of_ne nz (Ne.symm z))).mpr
      rw [mul_comm]
      refine le_trans (physicalCap hu hw old e (filter_subset (fun x => (p x).site 44=r) S) r
        (nearby h) (fun _ hx => (mem_filter.mp hx).2)) ?_
      apply mul_le_mul_of_nonneg_left _ nz
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (compress old.2.2.2.1 e)) (by norm_num)
  · cases kind 11 g <;> norm_num [targetMass,tightEdge]

#print axioms physicalCap
#print axioms tightLaw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
