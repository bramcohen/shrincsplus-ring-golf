import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨16,16,1,2586557984927882803661983,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,448097532285034744477910,63484860672963427558472,15755428896265349515]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [106923113083616424794094818262721989136909783364716464168,49101337656315002039709696347964442198176241399942121352,2879385127882273484418919366781422100725729252399405590,77382105773103960443663938614130443310441548021443066,1237397952277630095499353173619156173274394523513142,13469682525569582194597031264658961520716126054176,107001270235944716062474528879038106320580632752,644264148079107087027043346307961185682231954,3000896659734859498175067466306788031041472,10911794013946600286320264794970661445178,30981419499494976199251600857524799876,68120407942857861270487999320833373,113885026902613187796109883539946,140098926412597337651992344811,119243791391894736488868794,0,0]
def low0 := [0,0,0,0,0,0,0,0,436216102253579052721258,104598500954664176226025,0,0,0,0,0,0,0]
def wild1 := [244119137480520860017902834103690699402,367132758032489246319574318632755435433,246307010408700217977320261388113620528,97135354651614098803155475178626155959,24936339843576975266034045411605516912,4349915724176426792326753269586664835,520803211341291817232409233875392163,42029483698620307974537061967099207,2164827336508900927128172111973634,62930606161641594220174596222562,754760091395636583656895350858,385743448653086269110743886,147882249442490331731930,41256912861953012203,7921956569492671,937629330084,51640620]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16]))))))))))))))))) by decide +kernel]
  iterate 16 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
