import Uniform2754TransportBottomDriverLiveReserve
import Uniform2754TransportBottomDriverLivePath
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
section
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel sz (K × Coord)) (δ : Dig) (r : Starts) (T : DigTab)
open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal


open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Channel.Live

variable (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer)
    (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State) (past : Prop)

variable (V : Tape n → Channel sz (K × Coord))

structure Timed (j : ℕ) : Prop where
  agree : ∀ (i : Fin n) (h : History sz), h.length = j + i.val → ∀ d e : Tape n, d i = e i →
    (V d).grant h = (V e).grant h ∧ (V d).payload h = (V e).payload h ∧
    (V d).fiber h = (V e).fiber h ∧ (V d).other h = (V e).other h

theorem wrapped_timed : Timed (n:=n) (fun t => wrapped w a u draw (gate w) t c) 0 := by
  constructor
  intro i h eq d e same
  have he : h.length = i.val := by omega
  have hn : h.length < n := by omega
  have ne : (⟨h.length,hn⟩ : Fin n) = i := Fin.ext he
  have hr : routed w a u draw (gate w) d h = routed w a u draw (gate w) e h := by
    funext q v z
    simp only [routed,dif_pos hn,ne,same]
  exact ⟨rfl,rfl,by simp only [wrapped,hr],by simp only [wrapped,hr]⟩

variable (U : Tape (n+1) → Channel sz (K × Coord))
def tailChannel (z : Answer) (d : Tape n) := U (put z d)
theorem tail_timed (ok : Timed U es.length) (z : Answer) (v : Event sz) :
    Timed (tailChannel U z) (v::es).length := by
  constructor
  intro i h e d f hv
  apply ok.agree i.succ h
  · simp at e; simp; omega
  simp only [put,Fin.cons_succ,hv]

def pathAvg :=
  avg (fair n) (fun t => path (config game) (V t) (original (w.build a u)) frame pg es rel n L init
    (finalPay w a u t game C past))
#print axioms wrapped_timed
#print axioms tail_timed

open Uniform2754.Menu.Transport (packet Read Field)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg words frame_eq)
open ShrincsGolfCandidate.S2795.Wire
def Outside (j : ℕ) := ∀ b v (y : Read Menu.Half), j ≠ packet b v y
theorem no_fee (h : Outside (request (pg,es))) :
    atFee w a u (some ((pg,es),rel)) = 0 := by
  have hn : ¬(w.firstOperand (w.build a u).excluded rel (request (pg,es))).isSome := by
    unfold firstOperand RequestView.parse
    split
    · rename_i e
      obtain ⟨_,b,v,y,eq,_⟩ := e
      exact (h b v y eq).elim
    simp [classify]
  simp only [atFee,feeAt,if_neg hn,Rat.cast_zero,ENNReal.ofReal_zero]
theorem no_mark (h : Outside (request (pg,es))) (v : Answer) :
    ¬ atMark w a u v (some ((pg,es),rel)) := by
  rintro ⟨q,eq,_⟩
  cases pg with
  | done | sign => contradiction
  | ask j k =>
    simp only [Option.bind_some,observation] at eq
    split at eq
    · rename_i e
      obtain ⟨o,_,b,f,y,hh,_⟩ := of_decide_eq_true e.2
      exact h b f y hh
    contradiction

theorem no_sign : Outside (2^512) := by
  intro b v y h
  have lt : packet b v y < 2^512 := by
    cases y <;> first | exact Calls.Wire.Ring.bound _ | exact Calls.Wire.Root.bound _
  omega
theorem tag_outside {j : ℕ} (h : j % 2^64 = 3) : Outside j := by
  intro b v y eq
  rw [eq] at h
  cases y <;> simp only [packet,Calls.Wire.Ring.packet,Calls.Wire.Root.packet] at h <;> omega

theorem frame_tag (q : Query) (h : q.1 = 0) (k : unpackWord q.2 0 = 3) : Outside (addr q) := by
  have key := congrArg BitVec.toNat k
  simp only [unpackWord,BitVec.extractLsb'_toNat,Nat.mul_zero,Nat.shiftRight_zero] at key
  rw [addr,if_pos h]
  exact tag_outside key

theorem no_frame {q : Query} {z} (e : frame q = some z) : Outside (addr q) := by
  rcases z with ⟨r,m⟩
  rw [← frame_eq.mp e]
  exact frame_tag _ rfl (query_word 1 (by decide) (words r m) (j:=0) (by decide))
#print axioms no_frame
end

section
section
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel sz (K × Coord)) (δ : Dig) (r : Starts) (T : DigTab)
open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal


open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Channel.Live

variable (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer)
    (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State) (past : Prop)

variable (V : Tape n → Channel sz (K × Coord))

variable (U : Tape (n+1) → Channel sz (K × Coord))
def winNext (z : Answer) := past ∨ atMark w a u z (some ((pg,es),rel))

theorem expose {Y : Type} (dist : ProbComp Y) (next : Answer → Y → RunState sz (K × Coord))
    (future : Y → State) (l : ℕ)
    (branch : ∀ z (d : Tape n),
      path (config game) (U (put z d)) (original (w.build a u)) frame pg es rel (n+1) L init
        (finalPay w a u (put z d) game C past) =
      expectedValue dist (fun y => path (config game) (U (put z d)) (original (w.build a u)) frame
        (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
        (front pg es rel (finalPay w a u (put z d) game C past)))) :
    pathAvg w a u pg game C L es rel init past U =
    atFee w a u (some ((pg,es),rel)) + avg singleDraw (fun z => expectedValue dist fun y =>
      pathAvg w a u (next z y).1.1 game C l (next z y).1.2 (next z y).2 (future y)
        (winNext w a u pg es rel past z) (tailChannel U z)) := by
  unfold pathAvg
  rw [avg_put,←avg_const singleDraw (atFee w a u (some ((pg,es),rel))),←avg_add]
  apply congrArg (avg singleDraw)
  funext z
  have eq (d : Tape n) : front pg es rel (finalPay w a u (put z d) game C past) =
      fun y l => atFee w a u (some ((pg,es),rel)) +
        finalPay w a u d game C (winNext w a u pg es rel past z) y l := by
    funext y l'
    exact final_front w a u d game C es rel past z pg y l'
  simp only [branch z,eq]
  simp only [path,EV,expectedValue_add,ev_const,avg_add,avg_const]
  congr 1
  exact avg_ev (fair n) dist (fun t y => path (config game) (U (put z t)) (original (w.build a u)) frame
    (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
    (finalPay w a u t game C (winNext w a u pg es rel past z)))
#print axioms expose
end

variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel sz (K × Coord)) (δ : Dig) (r : Starts) (T : DigTab)
open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal


open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Channel.Live

variable (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer)
    (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State) (past : Prop)

variable (V : Tape n → Channel sz (K × Coord))

variable (U : Tape (n+1) → Channel sz (K × Coord))
local notation "X" => price game C
local notation "seen" => seenMain game.covered C

theorem digest_move {Y : Type} (dist : ProbComp Y) (future : Y → State)
    (price_ok : ¬seen init → expectedValue dist (fun y => phi game.covered C (future y).core)
      ≤ ENNReal.ofReal (X:ℝ)) :
    expectedValue dist (fun y => reserve X n (past ∨ seen (future y))) ≤
      reserve X (n+1) (past ∨ seen init) := by
  obtain ⟨lo,hi,_⟩ := rates game C
  by_cases e : past ∨ seen init
  · rw [(show reserve X (n+1) (past ∨ seen init) = fullCost X (n+1) from if_pos e),←full_add]
    exact (expectedValue_le_of_le _ (fun y => reserve_le lo hi _ _)).trans (le_add_left le_rfl)
  rw [(show reserve X (n+1) (past ∨ seen init) = Stopped.allowance X (n+1) from if_neg e)]
  refine carry_step lo hi _ _ _ _ (price_ok (fun h => e (.inr h))) ?_
  intro y
  rw [reserve]
  split
  · rename_i a
    rw [full_eq lo hi]
    exact add_le_add le_rfl (le_mul_of_one_le_right bot_le
      (seenMainPay _ _ _ (a.resolve_left (fun h => e (.inl h)))))
  exact le_self_add
#print axioms digest_move
theorem fresh_move :
    atFee w a u (some ((pg,es),rel)) + avg singleDraw (fun z =>
      reserve X n (winNext w a u pg es rel past z ∨ seen init)) ≤ reserve X (n+1) (past ∨ seen init) := by
  obtain ⟨lo,hi,_⟩ := rates game C
  let st := ((pg,es),rel)
  have hfee : atFee w a u (some st) ≤ ENNReal.ofReal (Menu.Transport.Probe.ceiling:ℝ) := by
    apply ENNReal.ofReal_le_ofReal
    apply Rat.cast_le.mpr
    simp only [feeAt]
    split
    · exact le_rfl
    exact div_nonneg Menu.exact_limits.1 (sub_pos.mpr Menu.exact_limits.2.1).le
  have small : Menu.c ≤ X := le_trans (show Menu.c ≤ Alt131.c by decide +kernel) (le_max_left _ _)
  by_cases e : past ∨ seen init
  · rw [(show reserve X (n+1) (past ∨ seen init) = fullCost X (n+1) from if_pos e),← full_add]
    refine add_le_add (hfee.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr Menu.exact_limits.2.2.1))) ?_
    rw [← avg_const singleDraw (fullCost X n)]
    exact avg_mono _ (fun _ => reserve_le lo hi _ _)
  rw [(show reserve X (n+1) (past ∨ seen init) = Stopped.allowance X (n+1) from if_neg e)]
  have key : ∃ q, ∀ z, atMark w a u z (some st) → protectedHit w a q z := by
    cases h : observation w a u (gate w) st with
    | none => exact ⟨default,by intro z; simp [atMark,h]⟩
    | some q => exact ⟨q,by intro z; simp [atMark,h]⟩
  obtain ⟨q,hq⟩ := key
  let f := fun z => ENNReal.ofReal (flag (protectedHit w a q z) : ℝ)
  have cap (z) : reserve X n (winNext w a u pg es rel past z ∨ seen init) ≤
      Stopped.allowance X n + unused X n * f z := by
    rw [reserve]
    split
    · rename_i hit
      have hm : atMark w a u z (some st) := by unfold winNext at hit; unfold st; tauto
      simp only [full_eq lo hi,f,flag,if_pos (hq z hm),Rat.cast_one,ENNReal.ofReal_one,mul_one,le_refl]
    exact le_self_add
  refine (add_le_add hfee (avg_mono singleDraw cap)).trans ?_
  rw [avg_add,avg_const]
  have eq : avg singleDraw (fun z => unused X n * f z) = unused X n * avg singleDraw f := by
    simp only [avg,mul_sum,mul_assoc]
  rw [eq,←add_assoc]
  exact (add_le_add le_rfl (mul_le_mul' le_rfl (average_flag w a q))).trans (local_add lo hi small n)
#print axioms fresh_move
end

section
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel sz (K × Coord)) (δ : Dig) (r : Starts) (T : DigTab)
open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal


open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Channel.Live

variable (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer)
    (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State) (past : Prop)

variable (V : Tape n → Channel sz (K × Coord))

variable (U : Tape (n+1) → Channel sz (K × Coord))
local notation "X" => price game C
local notation "seen" => seenMain game.covered C

def Bounded (n : ℕ) :=
  ∀ (pg : Raw sz Bool) (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State)
    (past : Prop) (V : Tape n → Channel sz (K × Coord)), Timed V es.length →
    pathAvg w a u pg game C L es rel init past V ≤ reserve X n (past ∨ seen init)
local notation "IH" => Bounded w a u game C n (sz:=sz)
theorem by_digest (ih : IH) (ok : Timed U es.length) (out : Outside (request (pg,es)))
    {Y : Type} (dist : ProbComp Y) (next : Answer → Y → RunState sz (K × Coord))
    (future : Y → State) (l : ℕ)
    (more : ∀ z y, ∃ e, (next z y).1.2 = e :: es)
    (price_ok : ¬seen init → expectedValue dist (fun y => phi game.covered C (future y).core)
      ≤ ENNReal.ofReal (X:ℝ))
    (branch : ∀ z (d : Tape n),
      path (config game) (U (put z d)) (original (w.build a u)) frame pg es rel (n+1) L init
        (finalPay w a u (put z d) game C past) =
      expectedValue dist (fun y => path (config game) (U (put z d)) (original (w.build a u)) frame
        (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
        (front pg es rel (finalPay w a u (put z d) game C past)))) :
    pathAvg w a u pg game C L es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  rw [expose w a u pg game C L es rel init past U dist next future l branch,
    no_fee w a u pg es rel out,zero_add,←avg_const singleDraw (reserve X (n+1) (past ∨ seen init))]
  apply avg_mono
  intro z
  have eq : winNext w a u pg es rel past z = past :=
    propext (or_iff_left (no_mark w a u pg es rel out z))
  rw [eq]
  refine le_trans ?_ (digest_move game C init past dist future price_ok)
  apply expectedValue_mono
  intro y
  apply ih
  obtain ⟨v,hv⟩ := more z y
  rw [hv]
  exact tail_timed es U ok z v
#print axioms by_digest
def pick (z : Answer) := U (put z (fun _ => 0))

def digestNext (q : Query) (k : BitVec 256 → Raw sz Bool)
    (z : Answer) (p : Option _root_.Alias29.Digest.Answer × State) : RunState sz (K × Coord) :=
  let v := PublicRun.visible (original (w.build a u)) rel
  let r := (cached q es).getD ((pick U z).fiber es q v p.1)
  ((k r,.read q r :: es),rel)

theorem hash_bound (ih : IH) (ok : Timed U es.length)
    (q : Query) (k : BitVec 256 → Raw sz Bool) {x m} (e : frame q = some (x,m)) :
    pathAvg w a u (.ask q k) game C L es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  refine by_digest w a u _ game C L es rel init past U ih ok (no_frame e)
    (hqStep (config game) x m init) (digestNext w a u es rel U q k) Prod.snd L
    (fun _ _ => ⟨_,rfl⟩) ?_ ?_
  · intro clear
    have h := hqStep_phi_le game.covered C (config game) x m init
    rw [unseen game.covered C _ clear,zero_add] at h
    exact h.trans (rates game C).2.2
  intro z t
  rw [path_hash (e:=e)]
  have h := (ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0))
    (by simp [put])).2.2.1
  simp only [h,digestNext,pick]
#print axioms hash_bound
end

variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel sz (K × Coord)) (δ : Dig) (r : Starts) (T : DigTab)
open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal


open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Channel.Live

variable (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer)
    (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State) (past : Prop)

variable (V : Tape n → Channel sz (K × Coord))

variable (U : Tape (n+1) → Channel sz (K × Coord))
local notation "X" => price game C
local notation "seen" => seenMain game.covered C

local notation "IH" => Bounded w a u game C n (sz:=sz)
def issueNext (m : Message) (k : Option (Signature sz) → Raw sz Bool)
    (z : Answer) (p : Option (Salt × _root_.Alias29.Digest.Answer) × State) : RunState sz (K × Coord) :=
  let y := fun i => rel i || (pick U z).grant es m i
  let v := PublicRun.visible (original (w.build a u)) y
  let r := (pick U z).payload es m v p.1
  ((k r,.issue m r :: es),y)
theorem issue_bound (ih : IH) (ok : Timed U es.length)
    (m : Message) (k : Option (Signature sz) → Raw sz Bool) :
    pathAvg w a u (.sign m k) game C (L+1) es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  refine by_digest w a u _ game C _ es rel init past U ih ok no_sign
    (signStep (config game) m init) (issueNext w a u es rel U m k) Prod.snd L
    (fun _ _ => ⟨_,rfl⟩) ?_ ?_
  · intro clear
    have h := signStep_phi_le game.covered C (config game) m init
    rw [unseen game.covered C _ clear] at h
    exact h.trans bot_le
  intro z t
  rw [path_sign]
  have h := ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0)) (by simp [put])
  simp only [h.1,h.2.1,issueNext,pick]
#print axioms issue_bound
def otherNext (q : Query) (k : BitVec 256 → Raw sz Bool)
    (z : Answer) (_ : State) : RunState sz (K × Coord) :=
  let v := PublicRun.visible (original (w.build a u)) rel
  let r := (cached q es).getD ((pick U z).other es q v)
  ((k r,.read q r :: es),rel)
theorem other_bound (quiet : game.oth = pure false) (ih : IH) (ok : Timed U es.length)
    (q : Query) (k : BitVec 256 → Raw sz Bool) (e : frame q = none) :
    pathAvg w a u (.ask q k) game C L es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  refine le_trans (le_of_eq (expose w a u _ game C L es rel init past U (otherStep (config game) init)
    (otherNext w a u es rel U q k) id L ?_)) ?_
  · intro z t
    rw [path_other (e:=e)]
    have h := (ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0))
      (by simp [put])).2.2.2
    simp only [h,otherNext,pick,id]
  · rw [Stopped.silent game quiet]
    refine le_trans ?_ (fresh_move w a u (.ask q k) game C es rel init past)
    apply add_le_add le_rfl
    apply avg_mono
    intro z
    rw [expectedValue_pure]
    exact ih _ _ _ _ _ _ _ (tail_timed es U ok z _)
#print axioms other_bound
end
end Uniform2754.Compiler.Tape
