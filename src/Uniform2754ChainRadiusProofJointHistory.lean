import Uniform2754ChainRadiusProofJointRanks
import Uniform2754ChainRadiusProofJointPositive
import Uniform2754ChainRadiusProofJointNumber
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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
