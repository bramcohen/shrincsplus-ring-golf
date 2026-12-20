import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,67,29⟩
def factors := Factors.ofNum 4263 5128 4421

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d3421b108878dfe000000000000000000000000000000000000d5421b108878dfe000000000000000000000000000000000000d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨46,65538,0xd5745ec4270c13000d546730033f204300d5f0fe4e2a9145a00d5b3d180d13991200d74b38becbdae0800d721033123750e200d7b8017c21ff3d500d77a2274df4fb2f00d91d8a92877951d00d7c5b9702db41c500d91ede8f078bcb600d31f5c67a829fc2⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨39,65538,0xd77b1a8391b8c4800d77da90aeed4aee00d77f56eb21631b300d74181c03958d6100d74edfde3c4786c00d7567dbe6aed03500d3213419dbf820900d511fdff5d4790400d558380ea23f68b00db7d71817d4485600d75e9c4b0b10f2b00db9e676e3ad65b900d77a6cb704032cc00dbb080a57dac2ae00d7807bca3af664600dba1e265331756000d75b5310a590e2500db4561af589f1ed00d58332c77f9a7f700d73394107b9928e00cdf23c12b6dcdb600d7765f116df9b4000d778ed98cb159e500d77a9b78fda40ab00d73cf05c789f36200d74a4e7a7b8de6d00d751ec5aaa3363600d312d647c9bc85e00d50acf165429c3000d551092599219b700d907a3f0b3abc9500d75a7df54b032c900d91ecf6308b881a00d775ea78cb7cfd300d92bcee4c690af800d77bc058173753f00d9226583f9553d000d756c1ace4d742700d7c3bf645060b9600d57c03de767cb2200d3944efde37fa8c00cdd25691703e995⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨46,69044,0xd70885d23cd091900d70af5510b4dfbd0000000000000000000d553d1cfa2ac61500d5652a7625f04e50000000000000000000d11ff1c76d90e5e00d1c614c87e6c8fe00db9a6c6ae62c8e400d767858681b673d00db7bee8aa87863700d747ce091322dbb00db47ad33ac3efb300d70ca0d7165b33200d9f75652278908d00d5706b0c02eeac800d9255eb8c688d4900d3247bb3ac6432300d365aeb82897f7c00cb689efa1a4c2900000000000000000000d7004158317b36f00d702a9d610d4f850000000000000000000d5449501bd22b5700d555bec82f0ba880000000000000000000cfdd2edccc9529300d192840510b994200d91e71b4678afbf00d75e83170ac15fa00d909f32de466d0d00d73f086fdb0749100d7cc0b595b5dcce00d7045096984b5e900d762c11c7b1c64300d560e19f3bfba9300d59e277ed36a8c500d30a05fe9f0ed3900cfec1aa517b572200c9c8a735f9b3b3a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨43,76452,0xd51111634c4ff4d000000000000000000000000000000000000d3340b59476c7ad000000000000000000000000000000000000cf23619079351cf00db16b1c4607081b00d5d787b8aea2ad500d9d0f5ea9da750000d581530e0fd464300d963884fb836e6200d513a2ab833974300d7dcb451e6f480900d342ea426b4bd4a00d5d8320db35756200cf9c3ec9c68d79700d10675cccacb56600c7cc780aaed90f6000000000000000000000000000000000000d3fc96c4f8194de000000000000000000000000000000000000d31483d30a4d46a000000000000000000000000000000000000cdaabe9e385dea800d787a1dee46079000d5c11d4722ba35600d747f34feb8bf5a00d56c5baef6cd22000d5f715ed5f215a600d500ca9a7342d6a00d552d220b2f181f00d322eeaf455634f00d3507a8fbdaa20200cf485626f5738f200cd6c6d15a6275ef00c70dcf8f59adff7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨165,81912,0xd58fe427e77c69100d3adc2067b2dc3100d5399897dbdef7a00d342837905c28b200d3bd3f8655a56cc00d199b344b24f9e600d31246cf2af1a0600cf947c6644147f200cfe554f326a954800cb64777f0e9660c00c9cc4425146d99b00c321cd91adf346a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨371,86104,0xcf11e7418f7f64400cf1926f573d8d7300cf1de9bb33a54fa00cb9cd15aa60409a00cbd603bdc47bd2200cbf69ac6136bec200c519a11ab2c430f00c7581ff3b9eb13200c7c678bcb4bddf700d5b000ae6872a5900d15c76a8aa72a6900d53b0dedcaabb8300cfecf820d0531db00d396c002d6bfbb600cf212812a10869a00d1b6bbd17698eac00cd05a47b42547c700cf3a00a80ee098100c905009d462827700c789aedbe3ed09300bf3e694f146715200cf12927fcb07c5200cf19d233af6138200cf1e94f96f2db0900cb9e33ded81d72a00cbd76641f6953b100cbf7fd4a458555200c51d378abd3eb9f00c759eb2bbf2857a00c7c843f4b9fb24000d513554e92860f700d15d3253de28ca100d393bf2fa2a493700cfee051ea133a1f00d305be81a68935800cf21d350dc90ca900d11c8c1e815581800cd0655bd5b6130f00cd9ce1dd126337400c905e63948c6c9c00c5e8a785c17893500bf424ca16b6357c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨428,88972,0xcb74d405c67989500cb7ded7478f82b60000000000000000000c91f36d89bf8b6700c942d6e5164a4a50000000000000000000c1ea242d7b2643f00c3df821eec93fe200d33a946205cf0d100cdf4ed2625a93af00d1bc413360b21af00cd56c1e67e4f5ec00d115b1356bcba3600cb843f8f4f2449900cf264c09df75f3b00c95a7e764d8c4a400cbb2bfd1ee0a27600c54e70b8a4c601500c3dff0824c8d55500bb994f042643ac90000000000000000000cb7669436b07cc700cb7f86a7df083aa0000000000000000000c9206b53bfb3c4a00c944199635e39da0000000000000000000c1eb5ba0e13c60600c3e0ab4b1b9ed7e00d191ea2ea50f31300cdf70abc6a2d60400d11d5673fdc3ae700cd5831326d25e5a00cf6605b26ff05d600cb85db755f7815a00cd7dc7b5bc0eb1900c95bca2bf5e0c0e00cb1c40819458e3f00c54f30974b5f88300c332880f9c79f8f00bb71d77b19bcbb6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨477,90340,0xc7f81aedd75374c000000000000000000000000000000000000c595857c647a8b9000000000000000000000000000000000000bfaf7231b33b22c00cfaf75c4ad4ed5800cb556ab7e42779800cf2c49f46f24e7000c9cc8c05b6efcd300cd7215d111f606700c900cbfe7f97ccd00cb82d5dcce4f86700c5bdb5c3d944b1200c916bbb6bc3ad6800c17313c98e09d0500c12ebd6e68eb92800b7c47a7a45b3371000000000000000000000000000000000000c7faa091636d85e000000000000000000000000000000000000c596cda355cf3e1000000000000000000000000000000000000bfa9224fe762cae00cf13eb1449646ed00cb576f660f3aa1f00cd8223698d7c03100c9cf2048add1b3700cbdd874869d765b00c90212cad7ee64200c9f613e7a06992000c5bf17d0331ff1600c76c7d557bc1e1d00c1704a51e65a5a700bf7eaf08405fae800b793cdbd2189080⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨511,91294,0xcf42d2678b1382e00c7cf583c2e457e400cdbc1bd3d4f32f300c7342c2dacf32f700cd0cc4ca4c47e4700c54f6f4d2e5679700cb0fdc3e85525a900c311c9dc43a2e8500c76b7cfdeb93a6500bd6fd811ff809e800bf7c2d0e3cc195b00b3b71ccef6212c2⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,92582,0xc17f055bc64f75d00c18ae4015e05f4e00c192afb3a11a30400bdf9383c450731d00bf23534271a479500bf39627e31c9b2400b76c00d981f60b200b9784ca03dc769200b9ea2b04d819a6000c97a4e4efbbb5a700c52864c7253509700c7ff8a3a7575caf00c3829859a0dcc4600c72d61c41865a8200c197ff5b318986400c52482245fb122500bf47620656d67fd00c16bfb3c76f267900bb17eda6a90538100b98d6cf096066d800b16a2cf05418a5000c17f055bc64f75d00c18ae4015e05f4e00c192afb3a11a30400bdf9383c450731d00bf23534271a479500bf39627e31c9b2400b76c00d981f60b200b9784ca03dc769200b9ea2b04d819a6000c97a4e4efbbb5a700c52864c7253509700c7ff8a3a7575caf00c3829859a0dcc4600c72d61c41865a8200c197ff5b318986400c52482245fb122500bf47620656d67fd00c16bfb3c76f267900bb17eda6a90538100b98d6cf096066d800b16a2cf05418a50⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨412,93451,0xbdda6b3da7e566f00bde7cded603004b0000000000000000000bb4c319a8d8547b00bb7a458dddfea580000000000000000000b5255ddbb0068fd00b70a02acf4abbd900c5d356e12ecf42900c16cb6605dff9e300c5395524166d2ec00bfd816a15995ea200c36fd9b1e1d415a00bdf11f65239750100c16afe1c32e9ddc00bb98ee12139c06500bdec8c051a1d65000b76db74fbda1a1800b70faf12320b1f200adba233d4ba50bf0000000000000000000bdda6b3da7e566f00bde7cded603004b0000000000000000000bb4c319a8d8547b00bb7a458dddfea580000000000000000000b5255ddbb0068fd00b70a02acf4abbd900c5d356e12ecf42900c16cb6605dff9e300c5395524166d2ec00bfd816a15995ea200c36fd9b1e1d415a00bdf11f65239750100c16afe1c32e9ddc00bb98ee12139c06500bdec8c051a1d65000b76db74fbda1a1800b70faf12320b1f200adba233d4ba50bf⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨481,93433,0xbb2e52aafb773fb000000000000000000000000000000000000b7cb6491150a4ec000000000000000000000000000000000000b1f47bd3c7f86fb00c31ea21733770bc00bdbf67ade4d086d00c1811f52522016800bd228fc01f146cc00bfc71acf48ea51300bb34b8018fdbf5200bdc6cd3980ad01700b7fd5fcc99b74a600bb393ad31a3fa9700b39c86e8f27610f00b34d9e303b48f0300a9f5b634e7a1207000000000000000000000000000000000000bb2e52aafb773fb000000000000000000000000000000000000b7cb6491150a4ec000000000000000000000000000000000000b1f47bd3c7f86fb00c31ea21733770bc00bdbf67ade4d086d00c1811f52522016800bd228fc01f146cc00bfc71acf48ea51300bb34b8018fdbf5200bdc6cd3980ad01700b7fd5fcc99b74a600bb393ad31a3fa9700b39c86e8f27610f00b34d9e303b48f0300a9f5b634e7a1207⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨575,93281,0xbf61c79b237716f00bb144b295b366ae00bddbd2f02bbdb6c00b967169b361884b00bd18a29eca04a7100b77b9a29636f76b00bb14c60fd4f7b3f00b52d6eb151de0ff00b76b7799f10d15f00af9d663a780d50000af7a6cdeb391a3600a5f6d2a9c2637f8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨340,98883,0xb3ea41718d80e2000b3f9662fc60c43000b501ac29085775600b1312f2fcf6947900b15f5af5cff5c7f00b179a9b4b3348a784a998fb332b5b26600aba9a1f20a1726000ad1769116d030ee00bd3b7e0bb8da59800b7b0fef7b55f0f200bb8f31da91d00ad00b70834c45948daa00b9b8296905e148f00b5050f7e0691d2700b790abde87e471400b18a5b557e124df00b3d88ea1f36620200ad402aa4f0d834a00abece2f9b55d0df00a374d5314c38c3c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨317,100048,0xb13387f7645b4fd00b13c1695e0593220000000000000000000ad961fdb453eb9100adcd64071842be20000000000000000000a753a375e0b74f300a92fb16c825833c00b98e1b2c2b2d62c00b50da709f20c0a200b7f2daaf265354e00b3464e20dbb5c9600b7120c76dba78c000b1420b808ea8cde00b3fb4a240ca8e8e00adf22720b2fdf2d00b143f1b759080f100a9a2f28b352333600a953631083decef009fe8a9cc78d3ff5⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨375,100286,0xad8dffa0b06f5d4000000000000000000000000000000000000ab1bd1a5cab9fea000000000000000000000000000000000000a52690321d38a4100b5f6b2424f8b8ed00b151925be68715500b53acc47dfeff4b00af98ea6a09e880c00b35b4d1dd21284a00ad963e2f62aefe500b144748c436231500ab39fd12326c7a700ada2b5447fba6f500a5dd9f55f7138d500a5b03be2005ae09009d1b9b5aa614400⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨444,100538,0xb3421acd181149700adac479f61ddfb500b19228fd9d2d4ba00ad027d596da031c00afb91abbc52885f00a9fd177fc87ebb400ad951f71510a84700a779c698d7dcdb800a9f1aa44597fda400a1ee99fd29d866400a1fd3d41d1b1a8800992acc1dae58d73⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,101587,0xa72540eb17fcdd100a72e42ce7a1170700a7342d3f7b5bb1a00a367ed670d52d5b00a39d58e1c90386400a3bbc8fbcbd8ce2849bf159549e04d52009df710bb08c1afe009f48161ce2cec1d00af9f6c30dc5ebec00ab101a0cfb3eb4b00af0009e63c2c86100a9439838ddade1d00ad136137674acde00a7383506dad53ac00a9ea8afda69029300a3cf1992647f22800a71dc8c1c0c5446009f76f018f1407e1009f373b8ae22dc470095cc522f46b3dae⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨284,102350,0xa37441852297c8000a37e793f0bd37af00000000000000000009fe7a4ff7e5f0c500a114114ba487509000000000000000000099a52247600ece4009b6fd23b4fe514d00ad05e1611c4470d00a7537f0af6d89b100ab410d062ceda2500a5921d683697f5200a959b80b4d18a9b00a38595f0c9a641f00a73aac733e0d26c00a12982163633c6800a38e82f4a583b66009bf59c737707c6d009bb52b0c3d45d70009333bc8f89624b5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨340,102306,0x9fe8d1b3ec864b60000000000000000000000000000000000009d5a9adba05eb5e0000000000000000000000000000000000009773645fc7b4d8e00a94cc6167a8957900a3ac854bb74c3b700a798eb00114f56b00a1fd99d3c967abf00a5bb92ced85c7f3009ff2be2eab518c800a398df29e342f1b009d7e28cfe5b277500a1067a54a7f6fa4009926418e95ecdac00991d516d2e25200008f6d80ac71de979⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102358,0xa5aec4acf74217c00a113082e1f08b4200a50861e83a33b03009f46a08dc53315b00a31dcb8c4ba69e5009d3db68241a38d600a103be24dfa4afb0099d58fc06debfb6009d3ef546c0997a100953afbc8d536a8900955576aac0632c3008b6ee3725a68071⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102941,0x996605190139bb8009970c87c50baa6a009977f74b016a0a30095b2af77a1cab1f0095f2ba646ae644d00970b77641cd00f2008da4d3153338e6600911eafdd49a41430091799cae709b38000a30bd0c9dc1c4bf009d54a3784330bc100a14551a065857bf009b8f4df13defaa1009f5952ff15a118400997cb90242cd280009d2fd5cc606f9de009716d7c1dc7718900995d031f5a51b640091b347e5469c709008ff2fea7e6a2d5a0083cf6aefff6136d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103542,0x959e4959059b0e00095aa75e9eb546bf000000000000000000091fefe3c3821caf009325e47709a4c2d000000000000000000089799ac3627866c008d2e7d2e2da904d009f3635f78802cc900998923754990b29009d76c651244f14d0097ca97a4543a87c009b8c81276b01fb70095b2cf4c1f19cc400995fc7298b9e84100933f0c14faae1c80095a2d1dad6000e4008dcc13d72d2b54300893fbe500dd5c11007d371ccb413fd4a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103835,0x91deb9b4ab50a590000000000000000000000000000000000008f2dc9aa86aed5f000000000000000000000000000000000000857d3d983a20f4c009b633e8b486ce2e0095c1a4202359fbf0099ab89bc1fc88a60095051f260a7959a0097c14a1e4c4fec10091e9c153f3716300095880007124a4f6008f5609aca310e3b0091b824228dbfa4c0089623dd36e55e1500811eb419ef73b6500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104805,0x978f16ddac075de0091f72dca1d089220095d9f48ab05e55200911f5784545aa7a0093e4df4793209e9008f02d1c7eddf4a000918e3186856de93008b3e47c2591904e008d77a56c94cece70081bb122bbc2997f0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107334,0x89b5c704f5d19090089cdb5f32a4d8330089db4309ac18fd000854881ff1a3d3c20085b4f34315905c30085ea56a7518b02b007911bd0e60b2b06007d4ebdb67d80824007dca40688b6d7e40093a9f70c57cb914008f09d80e671a59a0091e9f3fa41fc22a008d23d79b1d24248008fd7fc059b8cc750089e47ecdcd4fabc008d58f36b29ed0510087060886cd1876c0087cc8e37c9eee4d007f09a296d6367b10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110697,0x8583e16019dfe9d00859864013df7b2f0000000000000000000810ac06d1e1041c00816f0b95862bce10000000000000000000739c6204f2893f70079592cadf53e7c2008f9ffbe81efbcc9008b0034325535c4c008dce32a04dd598900890e6b9ccd87905008ba9413f180954a0085a5fc7d4eddf20008929d313d04c6ec0081acccfea7543fe0083ad32d12263764007b11ea2540295590000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113353,0x81553e8bef22bad0000000000000000000000000000000000007bfe1645a9255af0000000000000000000000000000000000006fa93c817c1b69d008b7a328ec8d656c0085cd1428eb929e5008999ee6000cc0890083d9b67e755bc2f00876e608b2aba69d0081644ac7d5cb02a0083f6263fa63a31c007d55c8f305c8b17007f7ebbcb02834e700759ca5f21c215ff0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115267,0x874792ff0b2804000818c6d52f85547500855ca5cd2ea4cfc007f8f08df066f23200832fe1fb7a52e06007d218c5552ad0cc007f9103aeb15783b0077e3d8b0ee78fa5007b228267d105589006bfc5c3c4b41b200000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 12836896080608756615303029476786608409020482223505374448321056020

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
