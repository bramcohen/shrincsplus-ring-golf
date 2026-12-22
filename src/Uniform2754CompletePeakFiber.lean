import Uniform2754CompleteTailFiber
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Density
variable {s n : ℕ}
variable {d : ℕ} {S : Finset Seed}

theorem tailAgreement (hd : d ≤ s) (hs : s ≤ 46) {x y : Seed}
    (cut : key s x = key s y)
    (readEq : Reentry.read (play x) d (s-d) = Reentry.read (play y) d (s-d)) :
    (key d x).2 = (key d y).2 := by
  funext i
  by_cases a : i.val < 46-s
  · exact congrFun (congrArg Prod.snd cut) ⟨i.val,a⟩
  have eq := congrFun readEq ⟨45-i.val-d,by omega⟩
  change bitAt x.2 (d+(45-i.val-d)) = bitAt y.2 (d+(45-i.val-d)) at eq
  rw [show d+(45-i.val-d) = 45-i.val by omega] at eq
  let j : Fin 46 := ⟨i.val,by omega⟩
  exact (bitRound j x.2).symm.trans (eq.trans (bitRound j y.2))

/-- Hold the last appointment site fixed. Charge one tail fiber for each
direction string from that site which arrives at the cut key. -/
theorem peakFixed (hd : d ≤ s) (hs : s ≤ 46)
    (closed : TailClosed (hd.trans hs) S) (a : Site)
    (atSite : ∀ x ∈ S, (play x).site d = a) (z : Key s) :
    (fiber S z).card * 2^(46-d) ≤ ceiling (2^(s-d)) * S.card := by
  let R := Reentry.fiber a.val (s-d) z.1.val
  let f := fun x => Reentry.read (play x) d (s-d)
  have maps : ∀ x ∈ fiber S z, f x ∈ R := by
    intro x hx
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    have endSite : (play x).site s = z.1 := congrArg Prod.fst eq
    have pos := Reentry.position (play x) d (s-d)
    rw [Nat.add_sub_of_le hd,atSite x mem,endSite] at pos
    exact mem_filter.mpr ⟨mem_univ _,pos.symm⟩
  rw [card_eq_sum_card_fiberwise maps, sum_mul]
  refine le_trans ?_ (Nat.mul_le_mul_right S.card (fiberCap a.val (s-d) z.1.val))
  change _ ≤ R.card * S.card
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun r _ => ?_
  let V := (fiber S z).filter fun x => f x = r
  rcases V.eq_empty_or_nonempty with e|⟨x,hx⟩
  · change V.card * _ ≤ _
    simp [e]
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (tailCopies _ closed (key d x).2)
  intro y hy
  obtain ⟨my,ey⟩ := mem_filter.mp hy
  obtain ⟨mx,ex⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_filter.mp my).1,tailAgreement hd hs
    ((mem_filter.mp my).2.trans (mem_filter.mp mx).2.symm) (ey.trans ex.symm)⟩

theorem peakAll (hd : d ≤ s) (hs : s ≤ 46)
    (closed : TailClosed (hd.trans hs) S) (z : Key s) :
    (fiber S z).card * 2^(46-d) ≤ ceiling (2^(s-d)) * S.card := by
  let f := fun x => (play x).site d
  rw [card_eq_sum_card_fiberwise (fun x (_ : x ∈ fiber S z) => mem_univ (f x)),
    card_eq_sum_card_fiberwise (fun x (_ : x ∈ S) => mem_univ (f x)),sum_mul,mul_sum]
  refine sum_le_sum fun a _ => ?_
  let B := S.filter fun x => f x = a
  have stable : TailClosed (hd.trans hs) B := by
    intro x hx v
    obtain ⟨mem,he⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨closed _ mem _,?_⟩
    exact (congrArg Prod.fst (keyRestore ((key d x).1,v) (history (hd.trans hs) x))).trans he
  have eq : (fiber S z).filter (fun x => f x = a) = fiber B z := by
    ext x
    simp only [fiber,B,mem_filter]
    tauto
  rw [eq]
  exact peakFixed hd hs stable a (fun x hx => (mem_filter.mp hx).2) z

theorem peakCopies (hd : d ≤ s) (hs : s ≤ 46)
    (closed : TailClosed (hd.trans hs) S) (z : Key s) :
    (fiber S z).card * (2^(46-s) * 2^(min (s-d) 11)) ≤ S.card := by
  have all : ∀ i : Fin 47, ceiling (2^i.val) * 2^(min i.val 11) ≤ 2^i.val := by decide +kernel
  have rate := all ⟨s-d,by omega⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(s-d))
  calc
    _ = (fiber S z).card * 2^(46-d) * 2^(min (s-d) 11) := by
      rw [show 46-d = 46-s+(s-d) by omega, pow_add]
      ring
    _ ≤ ceiling (2^(s-d)) * S.card * 2^(min (s-d) 11) :=
      Nat.mul_le_mul_right _ (peakAll hd hs closed z)
    _ = S.card * (ceiling (2^(s-d)) * 2^(min (s-d) 11)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ rate

#print axioms peakCopies
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
