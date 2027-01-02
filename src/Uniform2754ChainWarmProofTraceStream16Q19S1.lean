import Uniform2754ChainWarmProofTraceStream16Q19S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [627881415392625657527517057573373269780192413985724573,115306508403963335214292180224146271785875246496100139,3512536054788790069132980966145048167213704492049361,24783899077238098919621972658660127036057293774344,88248167710438939234119552889905760871142242086,198203476466376124604228180453198957032399899,311595412779363838066247710464010823560491,363396345444797654538328351417991081707,325166093306337632385842885794453140,216444795448447964599456676619381,0,0,0,0,0,0,0,0,0,0]
def low1 := [341746046651976443217621271,419848206851110665637660836,435593805531135684272078477,452572692520489776157280113,594356908594137601047728071,497254775698631441874140641,389432455436050360031168551,265936369587500354896681846,185257530195515469974580510,71565062699395025828533597,0,0,0,0,0,0,0,0,0,0]
def wild2 := [850619951782696119251184568270672702894,802221898938610997138356587229855910105,357965639786417491979618846225319021019,105884108017323991209786179722829583175,20909633681550936807856724120706134256,2828071947760165596359692616332258744,265970139517193153097564480315172956,17268868570967232463078884745029496,741150369107713418852904015965901,18688958947677812392538140819996,202874740078407342739903031001,208604214457024649051943814,171130452145553051383644,111374838847212780697,56805671072300230,22232159086004,6448476070,1306360,167,2]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18] ++ ([19])))))))))))))))))))) by decide +kernel]
  iterate 19 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
