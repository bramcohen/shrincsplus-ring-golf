import Uniform2754ChainRimQuote
import Uniform2754ChainRadiusProofJointValue
import Uniform2754ChainRadiusProofJointLedger
import Uniform2754ChainRadiusProofRank
import Uniform2754ChainRadiusProofJointPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

theorem synthetic {s p y n : ℕ} (lim : s+p ≤ n) (lo : y ≤ p) :
    ∃ (g : Fin n → Status) (S : Finset (Fin n)), S ⊆ Cohorts.eligible 8 g ∧
      (Cohorts.live g).card = s ∧ S.card = p ∧ (S ∩ layer 8 2 g).card = y := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (s:= (univ : Finset (Fin n))) (n:=s) (by simp;omega)
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq
    (s:=univ \ A) (n:=p) (by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ha];omega)
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (s:=S) (n:=y) (by omega)
  let g := fun j : Fin n =>
    if j ∈ A then Status.centered else
    if j ∈ Y then Status.released 6 0 1 false else Status.released 5 0 1 false
  have free (j : Fin n) (hj : j ∈ S) : j ∉ A := (mem_sdiff.mp (hS hj)).2
  have h : Cohorts.live g = A := by
    ext j
    rw [Cohorts.live,mem_filter]
    by_cases a : j ∈ A <;> by_cases b : j ∈ Y <;> simp [g,a,b,Status.live]
  refine ⟨g,S,?_,by rw [h,ha],hs,?_⟩
  · intro j hj
    by_cases b : j ∈ Y
    · exact mem_union_left _ (show j ∈ layer 8 2 g by
        rw [layer,if_pos (by decide)]
        exact mem_filter.mpr ⟨mem_univ _,0,1,false,by simp [g,free j hj,b]⟩)
    exact mem_union_right _ (mem_union_left _ (show j ∈ layer 8 3 g by
      rw [layer,if_pos (by decide)]
      exact mem_filter.mpr ⟨mem_univ _,0,1,false,by simp [g,free j hj,b]⟩))
  have eq : S ∩ layer 8 2 g = Y := by
    ext j
    by_cases a : j ∈ S
    · by_cases b : j ∈ Y <;> simp [a,layer,released,g,free j a,b]
    simp [a,mt (@hY j) a]
  rw [eq,hy]

theorem anyRank {s p y n : ℕ} (lim : s+p ≤ n) (lo : y ≤ p)
    (u : ℕ) (v : Mask) (F : ℕ → ℚ) (nn : ∀ j,0 ≤ F j) :
    max 0 (evalPowers u 8 v 1 s p y F) =
      ∑ j ∈ range (n+1), rankPrice u v s p y j * F j := by
  obtain ⟨g,S,h,rfl,rfl,rfl⟩ := synthetic lim lo
  refine (congrArg (max (0:ℚ)) (expandRanks u v S h F)).trans ?_
  exact max_eq_right (sum_nonneg fun j _ => mul_nonneg (rankNN u v S h j) (nn j))

theorem diagonal {freq : Code → ℕ} {cs : List Code} {x : Summary8}
    (h : Reached freq cs x) :
    x.2 = x.1 ∧ x.2 .shared = x.1 .count := by
  induction h with
  | zero => exact ⟨rfl,rfl⟩
  | @add cs c x i hi tail ih =>
    constructor
    · simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,ih.1]
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,ih.2,feature]

#print axioms anyRank
end Joint

end LatePair
end Duty
end

section
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

abbrev Rows := List Assignment.Block → ℚ

def fold (freq : Code → ℕ) (m t : ℕ) (W : ℕ → ℚ) (F : Rows) :=
  binSum (catalogue freq) (fun x =>
    if x.1 .count=m+t ∧ x.1 .age=t then W (x.1 .young) * F (residual freq x)
    else 0)

variable (freq : Code → ℕ) (m t : ℕ) (W : ℕ → ℚ)

theorem foldSum {U : Type} (I : Finset U) (F : U → Rows) :
    fold freq m t W (fun x => ∑ a ∈ I,F a x) =
      ∑ a ∈ I,fold freq m t W (F a) := by
  let V := fun (a : U) (x : Summary8) =>
    if x.1 .count=m+t ∧ x.1 .age=t then W (x.1 .young) * F a (residual freq x)
    else 0
  have h := binSumScale I (fun _ => 1) (catalogue freq) V
  simp only [one_mul] at h
  refine Eq.trans ?_ h
  apply congrArg (binSum (catalogue freq))
  funext x
  by_cases e : x.1 .count=m+t ∧ x.1 .age=t <;> simp [V,e,mul_sum]

theorem foldScale (a : ℚ) (F : Rows) :
    fold freq m t W (fun x => a * F x) = a * fold freq m t W F := by
  apply out
  intro x
  by_cases e : x.1 .count=m+t ∧ x.1 .age=t
  · simp only [if_pos e]
    ring
  simp [e]

theorem foldZero : fold freq m t W (fun _ => 0) = 0 := by
  simpa only [zero_mul] using foldScale freq m t W 0 (fun _ => 0)


open Polynomial

def slide (ctx : Context) (q : ℕ) (p : ℕ → ℚ[X]) (u : ℕ → ℕ → ℚ[X]) :=
  ∑ s ∈ range (ctx.extra+1),∑ r ∈ range (q+1),
    maskedCost q ctx.common (blended freq m t W s ctx.extra ctx.dark ctx.recent ctx.active)
      (p r*u s r)

theorem folded (ctx : Context) (q : ℕ) (p : ℕ → ℚ[X]) (u : ℕ → ℕ → ℚ[X]) :
    fold freq m t W (fun cs => together {ctx with blocks:=cs} q p u) =
      slide freq m t W ctx q p u := by
  simp only [together,slide,maskedCost]
  let V := fun s r a b cs => (p r*u s r).coeff ((q+1)*a+b) *
    kernelCost s ctx.extra ctx.dark ctx.recent ctx.active cs a b
  let A := range (ctx.common+1)
  let B := range (q+1)
  refine (foldSum freq m t W (range (ctx.extra+1))
    (fun s cs => ∑ r ∈ B,∑ a ∈ A,∑ b ∈ B,V s r a b cs)).trans ?_
  refine sum_congr rfl fun s _ => (foldSum freq m t W B
    (fun r cs => ∑ a ∈ A,∑ b ∈ B,V s r a b cs)).trans ?_
  refine sum_congr rfl fun r _ => (foldSum freq m t W A
    (fun a cs => ∑ b ∈ B,V s r a b cs)).trans ?_
  refine sum_congr rfl fun a _ => (foldSum freq m t W B (V s r a)).trans ?_
  exact sum_congr rfl fun b _ => foldScale freq m t W ((p r*u s r).coeff ((q+1)*a+b))
    (fun cs => kernelCost s ctx.extra ctx.dark ctx.recent ctx.active cs a b)

def plug (c : Cell) (cs : List Assignment.Block) : Cell :=
  { c with ctx:={ c.ctx with blocks:=cs } }

theorem lateSame (ctx : Context) (cs : List Assignment.Block) (b : Region) (q a r : ℕ) :
    latePart {ctx with blocks:=cs} b q a r = latePart ctx b q a r := by
  funext v
  cases v <;> rfl

theorem foldBill (c : Cell) (q : ℕ) (d : Fin 4) (l v : Mask) (s : Selection)
    (lim : c.ctx.common+c.ctx.extra ≤ q)
    (p : Region → ℕ → ℚ[X]) (u : Region → ℕ → ℕ → ℚ[X])
    (tp : ∀ b r, Tracks (PackedRow.earlyQuote q c.withheldCount c.debits d l s) (earlyPart c.ctx b q r) (p b r))
    (tt : ∀ b a r, Tracks (PackedRow.lateQuote q c.ctx.load c.limit v s) (latePart c.ctx b q a r) (u b a r)) :
    fold freq m t W (fun cs => (plug c cs).bill q d l v s) =
      ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
        slide freq m t W c.ctx q (p b) (u b) := by
  have h (cs : List Assignment.Block) := billMenus (plug c cs) q d l v s lim p u tp
    (fun b a r => by
      change Tracks _ (latePart {c.ctx with blocks:=cs} b q a r) _
      rw [lateSame]
      exact tt b a r)
  simp only [h]
  refine (foldSum freq m t W ([.short,.early,.late] : List Region).toFinset (fun b cs => together {c.ctx with blocks:=cs} q (p b) (u b))).trans ?_
  exact sum_congr rfl fun b _ => folded freq m t W c.ctx q (p b) (u b)

#print axioms foldBill
end Joint

end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

open Polynomial

abbrev EarlyTables := Region → ℕ → ℚ[X]
abbrev LateTables := Region → ℕ → ℕ → ℚ[X]

structure Certificate (c : Cell) (q : ℕ) (d : Fin 4) (l v : Mask) (s : Selection) where
  left : EarlyTables
  right : LateTables
  lead : ∀ b r, Tracks (PackedRow.earlyQuote q c.withheldCount c.debits d l s)
    (earlyPart c.ctx b q r) (left b r)
  tail : ∀ b a r, Tracks (PackedRow.lateQuote q c.ctx.load c.limit v s)
    (latePart c.ctx b q a r) (right b a r)

def generic (c : Cell) (q : ℕ) (d : Fin 4) (l v : Mask) (s : Selection) :
    Certificate c q d l v s :=
  let A := fun b r => tracks_exists (earlyFinite q c.withheldCount c.debits d l s)
    (earlyPart c.ctx b q r)
  let B := fun b a r => tracks_exists (lateFinite q c.ctx.load c.limit v s)
    (latePart c.ctx b q a r)
  ⟨fun b r => Classical.choose (A b r),fun b a r => Classical.choose (B b a r),
    fun b r => Classical.choose_spec (A b r),fun b a r => Classical.choose_spec (B b a r)⟩

def packedBlend (freq : Code → ℕ) (m t : ℕ) (W : ℕ → ℚ)
    (s R q H c D j : ℕ) :=
  ((D.factorial * R.descFactorial s : ℕ):ℚ) *
  ∑ k ∈ range (D+1), Signed.mix (sleepers (q-(D+s)) (H-k-s)) (ChainRim.price c) j *
    jointValue freq m t (D-k) k W

def billNumber (freq : Code → ℕ) (m t : ℕ) (W : ℕ → ℚ)
    (ctx : Context) (q : ℕ) (p : EarlyTables) (u : LateTables) :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
    ∑ s ∈ range (ctx.extra+1),∑ r ∈ range (q+1),
      maskedCost q ctx.common (packedBlend freq m t W s ctx.extra ctx.dark ctx.recent ctx.active)
        (p b r*u b s r)

theorem numberEq {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (hn : n ≤ 28)
    (m t : ℕ) (W : ℕ → ℚ) (hm : m ≤ 28) (ht : t ≤ 28)
    (c : Cell) (l v : Mask) (s : Selection)
    (lim : c.ctx.common+c.ctx.extra ≤ n)
    (cert : Certificate c n d l v s) :
    fold freq m t W (fun cs => (plug c cs).bill n d l v s) =
      billNumber freq m t W c.ctx n cert.left cert.right := by
  have key : blended freq m t W = packedBlend freq m t W := by
    funext a R q H b D j
    exact ticketBlend P hn m t W hm ht a R q H b D j
  rw [foldBill freq m t W c n d l v s lim _ _ cert.lead cert.tail]
  simp only [slide,key,billNumber]


#print axioms numberEq
end Joint

end LatePair
end Duty
end

section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

theorem residualValid (freq : Code → ℕ) (x : Summary8) : valid (residual freq x) := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  change 0 ≤ k.1
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

def coords (p t : ℕ) : Data8
  | .age => t
  | _ => p

def shell (n : ℕ) (d : Fin 4) (freq : Code → ℕ) (s μ p t j : ℕ) :=
  adjust (if μ=0 then 2 else 4) (histProfile n d freq s μ (coords p t) j)

theorem plugEq (n : ℕ) (d : Fin 4) (freq : Code → ℕ) (s μ p t j : ℕ)
    (x : Summary8) (h : Reached freq ten x) (hp : x.1 .count=p) (ht : x.1 .age=t) :
    adjust (if μ=0 then 2 else 4) (histProfile n d freq s μ x.2 j) =
      plug (shell n d freq s μ p t j) (residual freq x) := by
  have cnt : x.2 .count = p := by rw [(diagonal h).1,hp]
  have sh : x.2 .shared = p := (diagonal h).2.trans hp
  have ag : x.2 .age = t := by rw [(diagonal h).1,ht]
  simp only [histProfile,compressed,sh,cnt,ag]
  rfl

theorem sumCodes {U : Type} (I : Finset U) (freq : Code → ℕ) (F : U → Summary8 → ℚ) :
    (∑ i ∈ I,binSum (catalogue freq) (F i)) =
      binSum (catalogue freq) (fun x => ∑ i ∈ I,F i x) := by
  simpa only [one_mul] using (binSumScale I (fun _ => 1) (catalogue freq) F).symm

theorem sameCodes (freq : Code → ℕ) (F G : Summary8 → ℚ)
    (eq : ∀ x,Reached freq ten x → F x=G x) :
    binSum (catalogue freq) F = binSum (catalogue freq) G := by
  simpa only [one_mul,zero_mul,add_zero,catalogue] using
    affine freq ten F G (fun _ => 0) 1 0 (fun x hx => by simp [eq x hx])

def content (n u : ℕ) (d : Fin 4) (l v : Mask) (freq : Code → ℕ)
    (s μ p t j : ℕ) (x : Summary8) :=
  if x.1 .count=p ∧ x.1 .age=t then
    rankPrice u v s p (x.1 .young) j *
      (plug (shell n d freq s μ p t j) (residual freq x)).bill n d l v (program n d)
  else 0

theorem oneBand (n u : ℕ) (d : Fin 4) (l v : Mask) (freq : Code → ℕ)
    (s μ p t j : ℕ) (ht : t ≤ p) :
    fold freq (p-t) t (fun y => rankPrice u v s p y j)
      (fun cs => (plug (shell n d freq s μ p t j) cs).bill n d l v (program n d)) =
      binSum (catalogue freq) (content n u d l v freq s μ p t j) := by
  unfold fold content
  rw [Nat.sub_add_cancel ht]


theorem stockAge {freq : Code → ℕ} {cs : List Code} {x : Summary8}
    (h : Reached freq cs x) (sub : ∀ c ∈ cs,c ∈ ten) :
    x.1 .age ≤ stock freq cs .age ∧
    x.1 .count + stock freq cs .age ≤ stock freq cs .count + x.1 .age := by
  induction h with
  | zero => simp [stock]
  | @add cs c x i hi tail ih =>
    obtain ⟨ha,hc⟩ := ih (fun j hj => sub j (by simp [hj]))
    have b := mem_range.mp hi
    have l := (show ∀ c ∈ ten,c.2.2.2 ≤ 1 by decide) _ (sub c (by simp))
    simp only [stock,List.map_cons,List.sum_cons,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Prod.fst_add,Prod.smul_fst,feature,mul_one] at ha hc ⊢
    rcases Nat.eq_zero_or_pos c.2.2.2 with eq|eq
    · simp only [eq,mul_zero];omega
    simp only [show c.2.2.2 = 1 by omega,mul_one];omega

def totals (freq : Code → ℕ) := range (min 25 (mass freq (fun _ => 1)) + 1)

def ages (freq : Code → ℕ) (p : ℕ) :=
  (range (p+1)).filter fun t =>
    t ≤ stock freq ten .age ∧ p + stock freq ten .age ≤ mass freq (fun _ => 1) + t

def billAt (n u : ℕ) (d : Fin 4) (l v : Mask) (freq : Code → ℕ)
    (s μ : ℕ) (x : Summary8) :=
  if x.1 .count < 26 then max 0 (evalPowers u 8 v 1 s (x.1 .count)
    (x.1 .young) (fun j => max 0 ((adjust (if μ=0 then 2 else 4)
    (histProfile n d freq s μ x.2 j)).bill n d l v (program n d)))) else 0

theorem oneHistory (n u : ℕ) (d : Fin 4) (l v : Mask) (freq : Code → ℕ)
    (s μ : ℕ) (x : Summary8) (h : Reached freq ten x)
    (lim : s+mass freq (fun _ => 1) ≤ n) :
    billAt n u d l v freq s μ x =
    ∑ p ∈ totals freq,∑ t ∈ ages freq p,∑ j ∈ range (n+1),
      content n u d l v freq s μ p t j x := by
  obtain ⟨a,b⟩ := room h (fun _ t => t)
  rw [stockCount] at b
  have y := hotIdentity h (fun _ t => t)
  obtain ⟨hot,cold⟩ := stockAge h (fun _ t => t)
  rw [stockCount] at cold
  have atAge : x.1 .age ∈ ages freq (x.1 .count) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a),hot,cold⟩
  unfold billAt
  by_cases e : x.1 .count < 26
  · have mem : x.1 .count ∈ totals freq := mem_range.mpr (by omega)
    rw [if_pos e,sum_eq_single_of_mem (x.1 .count) mem]
    · rw [sum_eq_single_of_mem (x.1 .age) atAge]
      · rw [anyRank (n:=n) (by omega : s+x.1 .count ≤ n)
          (by omega : x.1 .young ≤ x.1 .count) u v
          (fun j => max 0 ((adjust (if μ=0 then 2 else 4) (histProfile n d freq s μ x.2 j)).bill n d l v (program n d)))
          (fun _ => le_max_left ..)]
        refine sum_congr rfl fun j _ => ?_
        rw [plugEq n d freq s μ _ _ j x h rfl rfl,content,if_pos ⟨rfl,rfl⟩,
          max_eq_right (billPositive (plug (shell n d freq s μ (x.1 .count) (x.1 .age) j) (residual freq x)) (residualValid freq x) n d l v (program n d))]
      intro t _ ht
      simp [content,Ne.symm ht]
    intro p _ hp
    simp [content,Ne.symm hp]
  rw [if_neg e]
  symm
  refine sum_eq_zero fun p hp => ?_
  have ne : x.1 .count ≠ p := by unfold totals at hp;have := mem_range.mp hp;omega
  simp [content,ne]

def histBlend (n u : ℕ) (d : Fin 4) (l : Mask) (freq : Code → ℕ)
    (s μ : ℕ) :=
  ∑ v : Mask, ∑ p ∈ totals freq,∑ t ∈ ages freq p,∑ j ∈ range (n+1),
    fold freq (p-t) t (fun y => rankPrice u v s p y j)
      (fun cs => (plug (shell n d freq s μ p t j) cs).bill n d l v (program n d))

theorem histBlendEq (n u : ℕ) (d : Fin 4) (l : Mask) (freq : Code → ℕ)
    (s μ : ℕ) (lim : s+mass freq (fun _ => 1) ≤ n) :
    histTotal n u d l freq s μ = histBlend n u d l freq s μ := by
  refine sum_congr rfl fun v _ => ?_
  let F := content n u d l v freq s μ
  refine (sameCodes freq (billAt n u d l v freq s μ)
    (fun x => ∑ p ∈ totals freq,∑ t ∈ ages freq p,∑ j ∈ range (n+1),F p t j x)
    (fun x h => oneHistory _ _ _ _ _ _ _ _ x h lim)).trans ?_
  rw [←sumCodes (totals freq) freq (fun p x =>
      ∑ t ∈ ages freq p,∑ j ∈ range (n+1),F p t j x)]
  refine sum_congr rfl fun p _ => ?_
  rw [←sumCodes (ages freq p) freq (fun t x => ∑ j ∈ range (n+1),F p t j x)]
  refine sum_congr rfl fun t ht => ?_
  rw [←sumCodes (range (n+1)) freq (F p t)]
  exact sum_congr rfl fun j _ => (oneBand n u d l v freq s μ p t j
    (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ht).1))).symm

#print axioms histBlendEq
end Joint

namespace Joint
theorem sizeShell (n : ℕ) (d : Fin 4) (freq : Code → ℕ) (s μ p t j : ℕ)
    (lim : s+mass freq (fun _ => 1) ≤ n) :
    (shell n d freq s μ p t j).ctx.common+(shell n d freq s μ p t j).ctx.extra ≤ n := by
  simp only [shell,adjust,histProfile,compressed,coords]
  omega

theorem allBands {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (hn : n ≤ 28)
    (u : ℕ) (l : Mask) (s μ : ℕ) (lim : s+mass freq (fun _ => 1) ≤ n)
    (cert : ∀ (v : Mask) (p t j : ℕ), Certificate (shell n d freq s μ p t j) n d l v (program n d)) :
    histTotal n u d l freq s μ =
      ∑ v : Mask,∑ p ∈ totals freq,∑ t ∈ ages freq p,∑ j ∈ range (n+1),
        billNumber freq (p-t) t (fun y => rankPrice u v s p y j)
          (shell n d freq s μ p t j).ctx n (cert v p t j).left (cert v p t j).right := by
  rw [histBlendEq n u d l freq s μ lim]
  refine sum_congr rfl fun v _ => sum_congr rfl fun p hp =>
    sum_congr rfl fun t ht => sum_congr rfl fun j _ => ?_
  unfold totals at hp
  unfold ages at ht
  have a := mem_range.mp hp
  have b := mem_range.mp (mem_filter.mp ht).1
  exact numberEq P hn _ _ _ (by omega) (by omega) _ _ _ _ (sizeShell _ _ _ _ _ _ _ _ lim) (cert v p t j)

#print axioms allBands
end Joint

end LatePair
end Duty
end

section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint
open Polynomial

abbrev Channel := Bool → ℕ → ℕ → ℚ

def lots (freq : Code → ℕ) (m t : ℕ) : Channel :=
  fun ordinary D k =>
    let a := lanePrice (coldGroups freq) 0 m (D-k)
    let b := lanePrice (hotGroups freq) 1 t k
    let c := lanePrice (quietGroups freq) 1 t k
    a * (if ordinary then c else b-c)

def term (ctx : Context) (q : ℕ) (p : EarlyTables) (u : LateTables)
    (D k : ℕ) :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
  ∑ s ∈ range (ctx.extra+1),∑ r ∈ range (q+1),∑ j ∈ range (q+1),
    (p b r*u b s r).coeff ((q+1)*D+j) *
      (((D.factorial * ctx.extra.descFactorial s : ℕ):ℚ) *
        Signed.mix (sleepers (ctx.dark-(D+s)) (ctx.recent-k-s))
          (ChainRim.price ctx.active) j)

def dotCost (N : ℕ) (L tab : Channel) :=
  ∑ D ∈ range (N+1), ∑ k ∈ range (D+1),
    (L false D k*tab false D k + L true D k*tab true D k)

def atRank (t : ℕ) (W : ℕ → ℚ) (ctx : Context) (q : ℕ) (p : EarlyTables) (u : LateTables) :
    Channel :=
  fun ordinary D k =>
    W (if ordinary then t else t-1) * term ctx q p u D k / 2048^D

theorem dotPrice (freq : Code → ℕ) (m t : ℕ) (W : ℕ → ℚ)
    (ctx : Context) (q : ℕ) (p : EarlyTables) (u : LateTables) :
    billNumber freq m t W ctx q p u =
      dotCost ctx.common (lots freq m t) (atRank t W ctx q p u) := by
  unfold billNumber maskedCost dotCost
  simp_rw [sum_comm (s:=range (q+1)) (t:=range (ctx.common+1))]
  simp_rw [sum_comm (s:=range (ctx.extra+1)) (t:=range (ctx.common+1))]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  simp only [packedBlend,mul_sum]
  simp_rw [sum_comm (s:=range (q+1)) (t:=range (D+1))]
  simp_rw [sum_comm (s:=range (ctx.extra+1)) (t:=range (D+1))]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp only [atRank,term,mul_sum,Finset.sum_div,←sum_add_distrib,lots,
    Bool.false_eq_true,if_false,if_true]
  refine sum_congr rfl fun b _ => sum_congr rfl fun s _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
  simp only [jointValue,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hk))]
  ring

theorem dotSum {U : Type} (I : Finset U) (N : ℕ) (L : Channel) (tab : U → Channel) :
    (∑ i ∈ I,dotCost N L (tab i)) =
      dotCost N L (fun a D k => ∑ i ∈ I,tab i a D k) := by
  simp only [dotCost,mul_sum,←sum_add_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

#print axioms dotPrice
end Joint

end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

def neutral (n : ℕ) (d : Fin 4) (s μ b A p t j : ℕ) :=
  adjust (if μ=0 then 2 else 4)
    (compressed n d s μ b A (fun _ => 0) (coords p t) j)

theorem neutralPlug (n : ℕ) (d : Fin 4) (s μ b A p t j : ℕ) (freq : Code → ℕ)
    (eb : mass freq (fun _ => 1)=b) (ea : mass freq (fun c => c.2.2.2)=A)
    (cs : List Assignment.Block) :
    plug (shell n d freq s μ p t j) cs = plug (neutral n d s μ b A p t j) cs := by
  subst b A
  rfl

def admissibleAges (b A p : ℕ) :=
  (range (p+1)).filter fun t => t ≤ A ∧ p+A ≤ b+t

theorem totalTerms (b A p : ℕ) (freq : Code → ℕ)
    (eb : mass freq (fun _ => 1)=b) (ea : mass freq (fun c => c.2.2.2)=A) :
    ages freq p = admissibleAges b A p := by
  have eq : stock freq ten .age = mass freq (fun c => c.2.2.2) := by simp [stock,feature,mass,ten]
  simp only [ages,eq,eb,ea,admissibleAges]

abbrev Table (n : ℕ) (d : Fin 4) (l : Mask) (s μ b A : ℕ) :=
  ∀ (v : Mask) (p t j : ℕ), Certificate (neutral n d s μ b A p t j) n d l v (program n d)

def tableDefault (n : ℕ) (d : Fin 4) (l : Mask) (s μ b A : ℕ) :
    Table n d l s μ b A :=
  fun v p t j => generic (neutral n d s μ b A p t j) n d l v (program n d)

def sharedTable (n u : ℕ) (d : Fin 4) (l : Mask) (s μ b A : ℕ)
    (M : Table n d l s μ b A) (p t : ℕ) : Channel :=
  fun a D k => ∑ v : Mask, ∑ j ∈ range (n+1),
    atRank t (fun y => rankPrice u v s p y j)
      (neutral n d s μ b A p t j).ctx n (M v p t j).left (M v p t j).right a D k

def lookup (b A : ℕ) (freq : Code → ℕ) (Y : ℕ → ℕ → Channel) :=
  ∑ p ∈ range (min 25 b+1), ∑ t ∈ admissibleAges b A p,
    dotCost (b-p) (lots freq (p-t) t) (Y p t)

theorem shareTable {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (hn : n ≤ 28)
    (u : ℕ) (l : Mask) (s μ b A : ℕ)
    (eb : mass freq (fun _ => 1)=b) (ea : mass freq (fun c => c.2.2.2)=A)
    (lim : s+b ≤ n) (M : Table n d l s μ b A) :
    histTotal n u d l freq s μ = lookup b A freq (sharedTable n u d l s μ b A M) := by
  rw [histBlendEq n u d l freq s μ (by omega),histBlend,totals,eb,lookup,sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [totalTerms b A p freq eb ea,sum_comm]
  refine sum_congr rfl fun t ht => ?_
  let Y := fun v j => atRank t (fun y => rankPrice u v s p y j)
    (neutral n d s μ b A p t j).ctx n (M v p t j).left (M v p t j).right
  let F := lots freq (p-t) t
  unfold sharedTable
  rw [←dotSum univ (b-p) F (fun v a D k => ∑ j ∈ range (n+1),Y v j a D k)]
  refine sum_congr rfl fun v _ => ?_
  rw [←dotSum (range (n+1)) (b-p) F (Y v)]
  refine sum_congr rfl fun j _ => ?_
  have ph := mem_range.mp hp
  unfold admissibleAges at ht
  have th := mem_range.mp (mem_filter.mp ht).1
  have size : (neutral n d s μ b A p t j).ctx.common+(neutral n d s μ b A p t j).ctx.extra ≤ n := by
    simp only [neutral,adjust,compressed,coords]
    omega
  simp only [neutralPlug n d s μ b A p t j freq eb ea]
  rw [numberEq P hn (p-t) t _ (by omega) (by omega) _ _ _ _ size (M v p t j),dotPrice]
  rfl

#print axioms shareTable
end Joint

namespace Joint

abbrev Tables (n : ℕ) (d : Fin 4) (b A : ℕ) :=
  ∀ (l : Mask) (s μ : ℕ),Table n d l s μ b A

def forAll (n : ℕ) (d : Fin 4) (b A : ℕ) : Tables n d b A :=
  fun l s μ => tableDefault n d l s μ b A

def fromTables (n u : ℕ) (d : Fin 4) (b A : ℕ) (freq : Code → ℕ) (incoming : Bool)
    (c : ℕ) (M : Tables n d b A) : Stack :=
  fun l _ s =>
    let f := (Partial.due incoming d l).card
    if s+b+f ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 then
      max 0 ((range (min f (n-s-b-f)+1)).sup' (by simp) (fun j =>
        lookup b A freq (sharedTable n u d l s (f+j) b A (M l s (f+j)))))
    else 0

theorem exactly {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (hn : n ≤ 28)
    (u : ℕ) (incoming : Bool) (M : Tables n d (n-w.k-E-L) w.x) :
    tightQuote n u d freq incoming (E+L) =
      fromTables n u d (n-w.k-E-L) w.x freq incoming (E+L) M := by
  have eb : mass freq (fun _ => 1) = n-w.k-E-L := by have := P.count; omega
  have ea : mass freq (fun c => c.2.2.2) = w.x := by
    rw [←P.hot,tierSize]
    simp [mass,ten,tier]
  funext l a s
  unfold tightQuote fromTables
  dsimp only
  simp only [eb]
  split
  · rename_i h
    have eq (μ : ℕ) := shareTable P hn u l s μ _ _ eb ea (by omega) (M l s μ)
    simp only [eq]
  rfl

#print axioms exactly
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
