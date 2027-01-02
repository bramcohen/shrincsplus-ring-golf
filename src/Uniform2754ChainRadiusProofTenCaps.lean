import Uniform2754ChainRadiusProofWide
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

variable {p : Paired.Pick (Fin n)}
local notation "F" => freeLabels g p

theorem eligibleFree (dom : Paired.History2754Arrival.domain 7 g) :
    F ∩ Cohorts.eligible 8 (Early.shape g) = F := by
  apply inter_eq_left.mpr
  intro j hj
  have idle := (mem_filter.mp hj).2.2
  have off : j ∉ Cohorts.live (Early.shape g) := by simp [Cohorts.live,Early.shape,idle]
  have no : j ∉ layer 8 1 (Early.shape g) := by
    intro e
    obtain ⟨i,k,m,h⟩ := (mem_filter.mp (show j ∈ released 7 (Early.shape g)
      from by simpa [layer] using e)).2
    have z := dom j
    cases x : g j with
    | pending | centered => simp [Early.shape,x,Early.gateAt] at h
    | released a b c e =>
      rw [x] at z
      have lt : a < 7 := z.1
      simp [Early.shape,x,Early.gateAt] at h
      split at h <;> omega
  by_cases a : j ∈ layer 8 2 (Early.shape g)
  · exact mem_union_left _ a
  by_cases b : j ∈ layer 8 3 (Early.shape g)
  · exact mem_union_right _ (mem_union_left _ b)
  exact mem_union_right _ (mem_union_right _ (by simp [Cohorts.old,a,b,no,off]))

def mass (freq : Code → ℕ) (v : Code → ℕ) := ∑ c ∈ ten.toFinset, freq c * v c

theorem histSum (dom : Paired.History2754Arrival.domain 7 g) (d : Fin 4) (v : Code → ℕ) :
    mass (pickFrequency d g p) v = ∑ j ∈ F,v (code d (g j)) := by
  have inc : ∀ j ∈ F, code d (g j) ∈ ten.toFinset := by
    intro j hj
    exact List.mem_toFinset.mpr (classified (dom j) (by simpa using (mem_filter.mp hj).2.2))
  rw [mass,←sum_fiberwise_of_maps_to inc (fun j => v (code d (g j)))]
  refine sum_congr rfl fun c _ => ?_
  unfold pickFrequency
  rw [eligibleFree dom,←smul_eq_mul,←sum_const]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

def kinds (freq : Code → ℕ) (k : ℚ × ℕ) :=
  mass freq (fun c => if ((c.2.2.1:ℚ)/2048,c.2.2.2) = k then 1 else 0)

theorem kindHist (dom : Paired.History2754Arrival.domain 7 g) (d : Fin 4) (k : ℚ × ℕ) :
    kinds (pickFrequency d g p) k =
      (univ.filter fun j : ↥(F) => ((unitsAt d (g j.val):ℚ)/2048,ageAt (g j.val))=k).card := by
  rw [kinds,histSum dom,card_eq_sum_ones,sum_filter]
  exact (Finset.sum_attach (F) (fun j => if ((unitsAt d (g j):ℚ)/2048,ageAt (g j))=k then 1 else (0:ℕ))).symm

def histProfile (n : ℕ) (d : Fin 4) (freq : Code → ℕ) (s μ : ℕ) :=
  compressed n d s μ (mass freq (fun _ => 1)) (mass freq (fun c => c.2.2.2)) (kinds freq)

theorem histEq (dom : Paired.History2754Arrival.domain 7 g) (d : Fin 4) (s μ : ℕ) :
    histProfile n d (pickFrequency d g p) s μ = profile d g p s μ := by
  rw [histProfile,histSum dom,histSum dom,funext (kindHist (p:=p) dom d)]
  simp only [sum_const,smul_eq_mul,mul_one]
  rfl

#print axioms histEq

def histTotal (n u : ℕ) (d : Fin 4) (m : Mask) (freq : Code → ℕ) (s μ : ℕ) :=
  ∑ v : Mask, binSum (catalogue freq) (fun x =>
    if x.1 .count < 26 then max 0 (evalPowers u 8 v 1 s (x.1 .count)
      (x.1 .young) (fun j => max 0 ((adjust (if μ=0 then 2 else 4)
      (histProfile n d freq s μ x.2 j)).bill n d m v (program n d)))) else 0)

theorem histTotalEq (dom : Paired.History2754Arrival.domain 7 g) (d : Fin 4)
    (m : Mask) (s μ u : ℕ) :
    histTotal n u d m (pickFrequency d g p) s μ = compTotal u d m g p s μ := by
  unfold histTotal compTotal compRow
  simp only [histEq dom]

def histQuote (n u : ℕ) (d : Fin 4) (freq : Code → ℕ) (incoming : Bool) : Stack :=
  fun m _ s =>
    let t := (Partial.due incoming d m).card*2
    let b := mass freq (fun _ => 1)
    if s+b ≤ n ∧ b+t ≤ n then
      max 0 ((range (t+1)).sup' (by simp) (histTotal n u d m freq s))
    else 0

theorem sizeEq (dom : Paired.History2754Arrival.domain 7 g) (d : Fin 4) :
    mass (pickFrequency d g p) (fun _ => 1) = (freeLabels g p).card := by
  rw [histSum dom]
  simp

theorem histQuoteEq (dom : Paired.History2754Arrival.domain 7 g) (d : Fin 4)
    (u : ℕ) (incoming : Bool) :
    histQuote n u d (pickFrequency d g p) incoming = supQuote u d g p incoming := by
  funext m t s
  have he := funext (fun μ => histTotalEq (p:=p) dom d m s μ u)
  simp only [histQuote,supQuote,he,sizeEq dom]

variable {incoming first : Bool}

open Paired.Duty in
theorem histPanel {w : Window} (lim : n ≤ 28) (h : Tagged 7 g w)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0) :
    terminalPanel (Event.width i) 26 d (netComputed guide i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first
        (histQuote n (Event.width i) d (pickFrequency d g p) incoming) := by
  rw [histQuoteEq h.fit.ready]
  exact supPanel lim h hp

#print axioms histPanel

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

variable {p : Paired.Pick (Fin n)} {u : ℕ} {w : Window}
local notation "F" => (freeLabels g p)
open Paired.Duty

theorem freeCount (h : Tagged 7 g w) (hp : Paired.weight g u 7 p ≠ 0) :
    (F).card + w.k + Paired.load p false + Paired.load p true = n := by
  have eq : (atAge 7 g 0).card = w.k := h.fit.k
  rw [←eq]
  apply Eq.trans _ (show (univ : Finset (Fin n)).card = n by simp)
  simp only [freeLabels,atAge,Paired.load,card_eq_sum_ones,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [(legalAge (h.fit.reach.1 j)).1]
  cases e : (g j).live with
  | true => simp [validOff hp j e]
  | false =>
    cases x : p j with
    | none => simp
    | some t => cases t <;> simp

theorem ageFree (h : Tagged 7 g w) (hp : Paired.weight g u 7 p ≠ 0) :
    atAge 7 g 1 ⊆ F := by
  intro j hj
  have t := (mem_filter.mp hj).2
  have idle : (g j).live ≠ true := fun a => by
    have := (legalAge (h.fit.reach.1 j)).1.mpr a
    omega
  refine mem_filter.mpr ⟨mem_univ _,?_,idle⟩
  cases e : p j
  · rfl
  apply False.elim;apply hp
  apply prod_eq_zero (mem_univ j)
  rw [e]
  cases m : g j with
  | centered | pending => simp [m,Paired.ageAt] at t
  | released a i rad mark =>
    rw [m] at t
    change min 4 (7-a)=1 at t
    simp [Status.live,sideRate,Status.rate,Paired.enter,show 7-a≤1 by omega]

def tier (c : Code) := if c.2.2.2 = 1 then 1 else if c.1 ≠ 1 then 2 else
  if c.2.2.1 ≠ 1 then 3 else (4:ℕ)

set_option maxHeartbeats 20000000 in
private theorem tierFinite :
    ∀ d : Fin 4, ∀ a : Fin 7, ∀ i : Fin 4, ∀ rad : Fin 5, ∀ m : Bool,
      (rad.val=1 ∨ rad.val=2 ∨ rad.val=4) →
      let s := Status.released a.val i.val rad.val m
      tier (code d s) =
        (if Paired.ageAt 7 s = 3 ∧ 1 < d.val then 4 else Paired.ageAt 7 s) ∧
      (tier (code d s) < 4 → (code d s).2.2.1 = 2 * badge s) := by decide +kernel

theorem tierCode {s : Status} (dom : Paired.History2754Arrival.regular 7 s)
    (off : s.live = false) (d : Fin 4) :
    tier (code d s) =
      (if Paired.ageAt 7 s = 3 ∧ 1 < d.val then 4 else Paired.ageAt 7 s) ∧
    (tier (code d s) < 4 → (code d s).2.2.1 = 2 * badge s) := by
  cases s with
  | centered => contradiction
  | pending => simp [tier,code,pay8,ageAt,unitsAt,Paired.ageAt,endUnits]
  | released a i r m =>
    obtain ⟨ha,hi,hr,_⟩ := dom
    exact tierFinite d ⟨a,ha⟩ ⟨i,hi⟩ ⟨r,by rcases hr with e|e|e <;> omega⟩ m hr

def tierSize (freq : Code → ℕ) (a : ℕ) := mass freq fun c => if tier c = a then 1 else 0

def bucket (d : Fin 4) (g : Fin n → Status) (p : Paired.Pick (Fin n)) (a : ℕ) :=
  (freeLabels g p).filter fun j => tier (code d (g j)) = a

theorem tierSizeEq (h : Tagged 7 g w) (a : ℕ) :
    tierSize (pickFrequency d g p) a = (bucket d g p a).card := by
  rw [tierSize,histSum h.fit.ready,←sum_filter,sum_const,smul_eq_mul,mul_one]
  rfl

theorem tierAt (h : Tagged 7 g w) {a : ℕ} (ha : a < 4) {j : Fin n} (hj : j ∈ F)
    (e : tier (code d (g j)) = a) :
    Paired.ageAt 7 (g j) = a ∧ (code d (g j)).2.2.1 = 2 * badge (g j) ∧
      (a=3 → d.val ≤ 1) := by
  have t := tierCode (h.fit.ready j) (by simpa using (mem_filter.mp hj).2.2) d
  exact ⟨by split at t <;> omega,t.2 (by omega),by split at t <;> omega⟩

theorem bucketSub (h : Tagged 7 g w) {a : ℕ} (ha : a < 4) :
    bucket d g p a ⊆ atAge 7 g a := by
  intro j hj
  obtain ⟨hf,e⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_univ _,(tierAt h ha hf e).1⟩

theorem shapeBounds (h : Tagged 7 g w) (hp : Paired.weight g u 7 p ≠ 0) (d : Fin 4) :
    let freq := pickFrequency d g p
    tierSize freq 1 = w.x ∧ tierSize freq 2 ≤ w.y ∧
      tierSize freq 3 ≤ (if d.val ≤ 1 then w.z else 0) := by
  dsimp only
  rw [tierSizeEq h,tierSizeEq h,tierSizeEq h]
  refine ⟨?_,(card_le_card (bucketSub h (by decide))).trans h.fit.y.le,?_⟩
  · have eq : bucket d g p 1 = atAge 7 g 1 := by
      refine Subset.antisymm (bucketSub h (by decide)) ?_
      intro j hj
      have hf := ageFree h hp hj
      have t := tierCode (h.fit.ready j) (by simpa using (mem_filter.mp hf).2.2) d
      exact mem_filter.mpr ⟨hf,by rw [t.1,(mem_filter.mp hj).2];simp⟩
    rw [eq];exact h.fit.x
  split
  · exact (card_le_card (bucketSub h (by decide))).trans h.fit.z
  rename_i nd
  suffices bucket d g p 3 = ∅ by simp [this]
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hf,e⟩ := mem_filter.mp hj
  exact nd ((tierAt h (by decide) hf e).2.2 rfl)

def tagAt (w : Window) (a : ℕ) := if a = 1 then w.tx else if a = 2 then w.ty else w.tz

def permitted (w : Window) (c : Code) :=
  c.2.2.1 ≤ 2 * Paired.budget (eraseThree (tagAt w (tier c))) ∧
  (tagAt w (tier c) = 3 → c.2.2.1 ≠ 4)

theorem markedCap (h : Tagged 7 g w) (d : Fin 4) (c : Code)
    (pos : 0 < tier c) (lo : tier c < 4) (cost : 2 < c.2.2.1) :
    pickFrequency d g p c ≤ 1 ∧ (0 < pickFrequency d g p c → permitted w c) := by
  have slot (j : Fin n) (m : j ∈ F) (e : code d (g j) = c) :
      Paired.ageAt 7 (g j) = tier c ∧ c.2.2.1 = 2 * badge (g j) := by
    have r := tierAt (d:=d) h lo m (congrArg tier e)
    exact ⟨r.1,e ▸ r.2.1⟩
  simp only [pickFrequency,eligibleFree h.fit.ready]
  constructor
  · apply Finset.card_le_one.mpr
    intro j hj k hk
    obtain ⟨mj,ej⟩ := mem_filter.mp hj
    obtain ⟨mk,ek⟩ := mem_filter.mp hk
    obtain ⟨aj,bj⟩ := slot j mj ej
    obtain ⟨ak,bk⟩ := slot k mk ek
    exact h.fit.reach.2 j k (by omega) (aj.trans ak.symm) (by omega) (by omega)
  intro live
  obtain ⟨j,hj⟩ := Finset.card_pos.mp live
  obtain ⟨m,e⟩ := mem_filter.mp hj
  obtain ⟨aj,bj⟩ := slot j m e
  have q : badge (g j) ≤ Paired.budget (eraseThree (tagAt w (tier c))) ∧
      (tagAt w (tier c) = 3 → badge (g j) ≠ 2) := by
    have l : tier c=1 ∨ tier c=2 ∨ tier c=3 := by omega
    rcases l with t|t|t <;> rw [t] at aj ⊢
    · exact ⟨h.fit.tx j aj,fun b => h.x b j aj⟩
    · exact ⟨h.fit.ty j aj,fun b => h.y b j aj⟩
    · exact ⟨h.fit.tz j aj,fun b => h.z b j aj⟩
  unfold permitted
  omega

structure Possible (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (freq : Code → ℕ) : Prop where
  count : mass freq (fun _ => 1) + w.k + E + L = n
  hot : tierSize freq 1 = w.x
  warm : tierSize freq 2 ≤ w.y
  cold : tierSize freq 3 ≤ (if d.val ≤ 1 then w.z else 0)
  marks : ∀ c ∈ ten, 0 < tier c → tier c < 4 → 2 < c.2.2.1 →
    freq c ≤ 1 ∧ (0 < freq c → permitted w c)

theorem possible (h : Tagged 7 g w) (hp : Paired.weight g u 7 p ≠ 0) (d : Fin 4) :
    Possible n d w (Paired.load p false) (Paired.load p true) (pickFrequency d g p) := by
  have z := shapeBounds h hp d
  exact ⟨by rw [sizeEq h.fit.ready];exact freeCount h hp,z.1,z.2.1,z.2.2,
    fun c _ => markedCap h d c⟩

#print axioms possible

abbrev Flags := Fin 6 → Bool

def flags (freq : Code → ℕ) : Flags :=
  ![decide (0 < freq (4,1,4,1)),decide (0 < freq (8,0,8,1)),
    decide (0 < freq (4,0,4,0)),decide (0 < freq (8,0,8,0)),
    decide (0 < freq (1,0,4,0)),decide (0 < freq (1,0,8,0))]

def decode (b x y z : ℕ) (f : Flags) : Code → ℕ
  | (1,0,1,0) => b-x-y-z
  | (1,0,2,0) => z - (f 4).toNat - (f 5).toNat
  | (1,0,4,0) => (f 4).toNat
  | (1,0,8,0) => (f 5).toNat
  | (2,0,2,0) => y - (f 2).toNat - (f 3).toNat
  | (4,0,4,0) => (f 2).toNat
  | (8,0,8,0) => (f 3).toNat
  | (2,1,2,1) => x - (f 0).toNat - (f 1).toNat
  | (4,1,4,1) => (f 0).toNat
  | (8,0,8,1) => (f 1).toNat
  | _ => 0

theorem sizes (freq : Code → ℕ) :
    mass freq (fun _ => 1) =
      freq (1,0,1,0) + tierSize freq 1 + tierSize freq 2 + tierSize freq 3 ∧
    tierSize freq 1 = freq (2,1,2,1) + freq (4,1,4,1) + freq (8,0,8,1) ∧
    tierSize freq 2 = freq (2,0,2,0) + freq (4,0,4,0) + freq (8,0,8,0) ∧
    tierSize freq 3 = freq (1,0,2,0) + freq (1,0,4,0) + freq (1,0,8,0) := by
  simp [tierSize,mass,ten,tier,Finset.sum_insert]
  omega

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
