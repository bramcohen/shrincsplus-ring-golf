import Uniform2754CompleteQuotientDensity
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 430000
set_option maxRecDepth 10000

namespace Coins.Account.CarrierEncode

variable {n s : ℕ} {k : Fin 3}

namespace OwnerCode
open Density

def off (k : Fin 3) (u : Site) :=
  univ.filter fun x : Seed => (raw u x).val < Event.width k ∧ raw u x ≠ u

theorem memOff {u : Site} {x : Seed} :
    x ∈ off k u ↔ (raw u x).val < Event.width k ∧ raw u x ≠ u := by
  simp only [off,mem_filter,mem_univ,true_and]

attribute [local irreducible] off

theorem offStable (k : Fin 3) (u : Site) : stable (off k u) := by
  intro x hx b
  rw [memOff] at hx ⊢
  exact hx

theorem offCard {u : Site} (hu : u.val < Event.width k) :
    (off k u).card = (Event.width k - 1) * Fintype.card Tape := by
  let t : Fin (Event.width k) := ⟨u.val,hu⟩
  let embed := fun v : Fin (Event.width k) => (⟨v.val,
    lt_of_lt_of_le v.isLt ((Event.limits k).2.trans (by decide))⟩ : Site)
  let send := fun p : Fin (Event.width k) × Tape => (AnyCut.normal u 0 0 (embed p.1),p.2)
  have inj : Function.Injective send := by
    intro x y h
    have m : AnyCut.normal u 0 0 (embed x.1) = AnyCut.normal u 0 0 (embed y.1) :=
      congrArg Prod.fst h
    rw [normalEq] at m
    have v := congrArg Fin.val m
    have d := congrArg Prod.snd h
    exact Prod.ext (Fin.ext v) d
  have eq : off k u = ((univ.erase t) ×ˢ univ).image send := by
    ext x
    rw [memOff]
    constructor
    · rintro ⟨h,ne⟩
      refine mem_image.mpr ⟨(⟨(raw u x).val,h⟩,x.2),mem_product.mpr
        ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,mem_univ _⟩,Prod.ext (normalizeRaw u x) rfl⟩
      intro e
      apply ne
      have g := congrArg Fin.val e
      exact Fin.ext g
    intro h
    obtain ⟨p,m,rfl⟩ := mem_image.mp h
    rw [show raw u (send p) = embed p.1 from rawOffset ..]
    refine ⟨p.1.isLt,fun e => (mem_erase.mp (mem_product.mp m).1).1 ?_⟩
    have g := congrArg Fin.val e
    exact Fin.ext g
  rw [eq,card_image_of_injective _ inj,card_product,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,card_univ]

#print axioms offCard

def trimmed (u : Site) (s : ℕ) (x : Seed) :=
  if u.val < (raw u x).val then serial u s x - 2049*(2^s/2049)
  else serial u s x

theorem trim {u : Site} {x : Seed} (hu : u.val < Event.width k) (h : x ∈ off k u) (s : ℕ) :
    trimmed u s x + 2049*(2^s/2049) < Event.width k * 2^s ∧
    trimmed u s x % 2049 = serial u s x % 2049 ∧
    (u.val < (raw u x).val ↔ u.val*2^s ≤ trimmed u s x) := by
  rw [memOff] at h
  obtain ⟨lim,b⟩ := h
  have z : serial u s x < Event.width k * 2^s := flatten_lt lim _
  unfold trimmed
  split
  next h =>
    have d := Nat.mul_le_mul_right (2^s) h
    rw [Nat.succ_mul] at d
    have v : (raw u x).val * 2^s ≤ serial u s x := Nat.le_add_right _ _
    omega
  next h =>
    have d : (raw u x).val < u.val := lt_of_le_of_ne (le_of_not_gt h) (fun e => b (Fin.ext e))
    have q : serial u s x < u.val*2^s := flatten_lt d _
    have t := Nat.mul_le_mul_right (2^s) hu
    rw [Nat.succ_mul] at t
    omega

def offCap (k : Fin 3) (s : ℕ) := (Event.width k * 2^s + 2048) / 2049 - 2^s / 2049

theorem offFiber {u : Site} (hu : u.val < Event.width k) (hs : s ≤ 46) (z : Density.Key s) :
    (Density.fiber (off k u) z).card ≤ offCap k s := by
  rw [← card_range (offCap k s)]
  apply card_le_card_of_injOn (fun x => trimmed u s x / 2049)
  · intro x hx
    simp only [Finset.mem_coe,Density.fiber,mem_filter] at hx
    have a := (trim hu hx.1 s).1
    apply mem_range.mpr
    unfold offCap
    dsimp only
    omega
  intro x hx y hy e
  dsimp only at e
  simp only [Finset.mem_coe,Density.fiber,mem_filter] at hx hy
  have hxy := hx.2.trans hy.2.symm
  have site : (play x).site s = (play y).site s := congrArg Prod.fst hxy
  rw [← motionNormal u x,← motionNormal u y,normalEq] at site
  have r := congrArg Fin.val site
  rw [serialPos,serialPos] at r
  obtain ⟨_,mx,bx⟩ := trim hu hx.1 s
  obtain ⟨_,my,by'⟩ := trim hu hy.1 s
  have eq : trimmed u s x = trimmed u s y := by omega
  apply serialInj (u:=u) hs _ hxy
  have keep (v : Seed) (h : u.val < (raw u v).val) :
      2049*(2^s/2049) ≤ serial u s v := by
    have t := Nat.mul_le_mul_right (2^s) h
    rw [Nat.succ_mul] at t
    unfold serial
    omega
  by_cases b : u.val < (raw u x).val
  · have c : u.val < (raw u y).val := by omega
    rw [trimmed,if_pos b,trimmed,if_pos c] at eq
    have := keep x b
    have := keep y c
    omega
  have c : ¬u.val < (raw u y).val := by omega
  simpa only [trimmed,if_neg b,if_neg c] using eq

theorem offBound {u : Site} (hu : u.val < Event.width k) (hs : s ≤ 46) :
    Density.bounded s (off k u) ((offCap k s : ℚ) / 2^s) := by
  intro z
  rw [div_mul_cancel₀ _ (by positivity)]
  exact Nat.cast_le.mpr (offFiber hu hs z)

#print axioms offBound

/-- Constant-site slices of a density bound pay a full sparse credit.
The two directions past the physical horizon supply the factor four. -/
theorem sparseOfBound {S : Finset Seed} {d : ℚ} (hs : s ≤ 44) (hd : 0 ≤ d)
    (bd : Density.bounded s S d)
    (same : ∀ x ∈ S, ∀ y ∈ S, (play x).site s = (play y).site s) :
    Sparse play blank S s (d * 2^46) := by
  intro T sub agree
  have mass : (Fintype.card Coins.Pair : ℚ) * (d * 2^s * 2^(44-s)) = d * 2^46 := by
    have c : (Fintype.card Coins.Pair : ℚ) = 4 := by norm_num [Coins.Pair]
    rw [c,mul_assoc d,←pow_add,Nat.add_sub_of_le hs]
    ring
  rw [←mass,←card_univ]
  refine groupCount (fun x : Seed => taps x.2) T univ (fun _ _ => mem_univ _) _ _ ?_
  intro U u e
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases U.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · simp only [card_empty,Nat.cast_zero]
    positivity
  apply le_trans _ (bd (Density.key s y))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  apply mem_filter.mpr
  refine ⟨sub (u hx),Prod.ext (same _ (sub (u hx)) _ (sub (u hy))) (funext fun i => ?_)⟩
  change x.2 ⟨i.val,_⟩ = y.2 ⟨i.val,_⟩
  have bits := e x hx y hy
  by_cases a : i.val=0
  · simp only [a]
    exact congrArg Prod.snd bits
  by_cases b : i.val=1
  · simp only [b]
    exact congrArg Prod.fst bits
  have h := (agree x (u hx) y (u hy)).2 (45-i.val) (by omega) (by omega)
  simpa only [play,through,bitAt,show 45-(45-i.val)=i.val by omega] using h

#print axioms sparseOfBound

theorem centerReady {S : Finset Seed} {d : ℚ} {w : Contacts.Path}
    (hs : s ≤ 44) (hd : 0 ≤ d) (bd : Density.bounded s S d)
    (atSite : ∀ x ∈ S, (play x).site s = w.site s) :
    Account.ready w s S (.ordinary (.center (d * 2^46))) := by
  intro U sub
  rw [Account.valid] <;> try simp
  refine Credit.shrink ?_ sub
  exact ⟨sparseOfBound hs hd bd (fun x hx y hy =>
    (atSite x hx).trans (atSite y hy).symm),atSite⟩

theorem goneReady {S : Finset Seed} {d : ℚ} {w : Contacts.Path} {a : ℕ}
    (hs : s ≤ 36) (ha : s ≤ a) (hd : 0 ≤ d) (bd : Density.bounded s S d)
    (same : ∀ x ∈ S, ∀ y ∈ S, (play x).site s = (play y).site s)
    (away : ∀ x ∈ S, Released (play x) w s 2) :
    Account.ready w a S (.ordinary (.gone s (d * 2^46))) := by
  intro U sub
  rw [Account.valid] <;> try simp
  refine Credit.shrink ?_ sub
  exact ⟨ha,hs,sparseOfBound (by omega) hd bd same,same,away⟩

#print axioms centerReady
#print axioms goneReady

end OwnerCode
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
