import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR34K0N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,28,34⟩
def factors := Factors.ofNum 5394 10244 6095

private def p34 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d541ba9567f689600d541ba9567f68960000000000000000000d741ba9567f689600d741ba9567f68960000000000000000000d941ba9567f689600d941ba9567f689600d192293ac1f42bb00d141ba9567f689600d392293ac1f42bb00d341ba9567f689600d592293ac1f42bb00d541ba9567f689600d792293ac1f42bb00d741ba9567f689600d992293ac1f42bb00d941ba9567f689600db92293ac1f42bb00d9014856b0e6bd3⟩
private def g34 := p34.grid factors row 34 Table.last
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) (Suffix.last factors row) ck34

private def p33 : Recipe := ⟨668,65538,0xd5be66b17c4d5f7000000000000000000000000000000000000d7222c018eaa471000000000000000000000000000000000000d74ddebd585ba4200d903a4eedba2dfc00d3f8c80acc79fee00d95a8ed661d663900d5510155ba9f48e00d9cde1c8fbe9ef800d5bed72142df7a300db32914a5ba47d500d723aed02d7e4cc00db8d76a2557aa8600d75a105501e905000db990f53dfe10a900cf8676b955f2324000000000000000000000000000000000000d9153bd30928b2f000000000000000000000000000000000000d9684151e565573000000000000000000000000000000000000d99de60f9b51e5000d7623a93b750b7700d739ab81d1e738100d7d8c38c9eb22dc00d7a2b838a3e5a8700d93ae811b5fd27500d915821fec406cc00d9a173c20a05b4200d96a250485c238d00db0cb96a33afbe200d9ad25936237cfc00db0113bec2a6dae00d198953b80cc570⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨947,65538,0xd97c0ea1d56bdec00d93aa2cc8e68fc700d99b95c34139dc600d951b95cdc26be800d9aab567ba9753500d9536faf653214900d9963e19d7a87d200d92a972974bf40300d92ae373fcccc7d00d71bcd275b8a8c500d3019ff0a00b32500cd790730422c26a⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨440,69842,0xd791e6b83be0ca700d797e82ae3a94ba00d79bd9eb58d88dd00d5bdb7b374cd14c00d5e7f0ac6c4970d00d5ffff7a8615ebc36cf0d9995610dcba00d1ca0d32aebb80100d33ce0e5aeacb1e00dd50d9c7c99997200d925b941f53fd1c00dd327d0a21affeb00d90696f678d86c300dd00b3fa01c514500d79e89db40a0a8900db75be6c7153c4100d707a1d157050a900d9845bc4fc0d33b00d372a52599bd8f000d18d0e05c67039100c7ce6baa968b1b400d792da231df39e000d798db95c5bc1f300d79ccd563aeb61600d5bf1d1868db0fa00d5e9561160576bb00d700b26fbd11f3536cf17573b15e5a9900d1ccf71e1d045b600d33e55db65d11f800dbd6076f4e8b60900d9265211ac3e25200dbad1e667a0d11b00d9072547d9f7dd100db68a29a326d44a00d79f7d4622b37c200db07e03e7f2b20400d7085483d10c08000d913816df5a3e1100d3741a1b50e1fc900d1076a9770ab9ed00c7db38813571ae9⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨663,77790,0xd5602455e85491b00d565ef381319bf70000000000000000000d34ef07363fd3b500d36ee38600ab4c90000000000000000000cb735c1eb0143dc00cf097db2422e7b900db90e9c5fb8c85a00d750550fd50749600db456b0b556b7b600d70a97a85d16abd00d9dda13f24f361300d569ee5f28b49d900d92c39552a126d800d383efbc878f57200d7060e411b5631900cf97c95e552282900cd3eb31877082f400c3e04b486cf72110000000000000000000d561f30012a699200d567c0b2c0e2a300000000000000000000d3511b448bd472000d3711caaacda73d0000000000000000000cb80bf73de6b2db00cf0cab2f2ad3e7800db19c7f1e32482600d751cf5eff67a4800d9cb711acfe858b00d70bd28d19ab89b00d95259df22d4cd100d56bc1c4b8099af00d7aba8bf607f9fe00d38631f87a14e5700d5774867259206a00cf9b3d29a58b4b900cbc697bc1e9abea00c3e245ce1b8a2b7⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨707,83367,0xd304a9bcabdbf82000000000000000000000000000000000000cfc4c57cee4b5e0000000000000000000000000000000000000c9223b99a237cef00d9686a3aadeed3100d52686017ae204d00d90fe73f5d5f1d400d3b0061d236bc5e00d76d733ff60ca9500d308966837dbf3000d59cb6a5566ee7000cfecbfbeade472b00d332c77165250c900cb656a6c0e6ddbb00c953bb83d78906600bf9c4852878634f000000000000000000000000000000000000d306ce54f6858a4000000000000000000000000000000000000cfc944db2efa20c000000000000000000000000000000000000c92bc47901a51cc00d7fd152bec7472d00d5289cda7034e7200d781fe5d51c4a4f00d3b33f8cef6ae7b00d704648f57f1e0200d30abf34a3a721b00d527f6b1df9476c00cff1659fb791ddf00d1bb7eb365af4d700cb6a9f7941ea89100c7ec5242b8f525500bfa1a69c0a3f1b7⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨779,87710,0xd57ff082d1ae18b00d1b64d8eac2f01b00d5137eedbce976100d12e8dd112e76da00d359767731a170d00cf52971ab7a9f3800d1627646f88742a00cd0e8cb1586d50500cdb8af46b57acd700c5c5ed2c690575f00c3c01554a5fd42300bb06482475e2111⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨656,91760,0xcb5e2cb8972653b00cb6a27f3eec26cc00cb72066c488722a00c7838df6e1488af00c7d011bfc67b74e00c7fbaa9a050ed8c00bf038efc297b0ec00c17d35f8d213eb800c304dd0d9a4208500d3668dbb9a7cb4700cf1a03b3b29e82e00d1e5db37ff82d2d00cd6f239cedff91900d119cd95359bbf800cb7762de3418fa400cf0132a9779e40600c90baa70709f17900c9facf87a7aa79f00c32fdcad097ead500bfe4b4d48f1f3e600b74f6a88bfa2b5f00cb60dd9e55952ac00cb6cd8d9ad3143d00cb74b75206f5f9c00c788374b7cd580200c7d4bb1462086a000c90029f7504de6f36bf187aa649d998600c18408fc0f1dcb600c308468f38c6f8300d364e1b331c67f600cf1bba12177c5ad00d1e6dfa9ffcf17b00cd717594c995d0900d11c19009ca5fd600cb7a13c3f287d1500cf069a0db116f5f00c90dff1abe6592300cb0c62c12793da900c333462ea8039d500bff8b224064511700b757730ba8cff62⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨686,95125,0xc772d419d92777500c77f7f3e3bb0c330000000000000000000c39c473afac2f8b00c3ee63c935477e80000000000000000000bb78dac60cc3c5a00bdd0b0534f0d44600cf9f510ade7258d00cb41d373619ea3d00cf0f1b5d9766bf100c992a3a32bf8e1200cd2dd0c68ddd41700c7885424649234200cb0ce31d386042d00c512a645486501a00c722cc1302598e200bf5b8bb7016dbc400bd1d14f66c22a8200b382cb0f13bde080000000000000000000c778cbed8f1119300c7858700341bf1d0000000000000000000c3a5da513deff0200c3f8568af59779c0000000000000000000bb9eb57ca02851300bde1a76b9570f0900cf9e701e371b10500cb46014ba8f5eb000cf10734e39c18ad00c99828e13a3bd9f00cd30fb5fc0000b800c78e66c0dab4d5c00cb12882e287d3a700c517be00de6276000c72f6274385cacf00bf64abed11ad16200bd275b84262583200b392711bc7fc177⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨687,96933,0xc38ceda97f66e6d000000000000000000000000000000000000bfe34b862c3e087000000000000000000000000000000000000b924d0796eb5b5d00cbc16c9c40f1efb00c7598119861d14400cb2042bcc4e832000c5a8cea23ace70c00c93c16fd946e58600c397cd9f16bbeb100c718d92397d272500c1199c4444152a700c33a24a5e57e28f00bb40045903a07d900b93aaab4bc7306500af654a4f73a5f0a000000000000000000000000000000000000c39df5a65f30fa7000000000000000000000000000000000000bfffe1e35036422000000000000000000000000000000000000b95c107f0bf089900cf895b1f8297c0c00c765a2321e8f93400cdf898d2b02ef4500c5b88542d94da3200cd14a7df51b9d4400c3a8f4021fc179e00c9eb9f196e2342800c1284823991ea5100c712f3b3732cbbb00bb5c51b5cba7c7d00bd136908d0306cc00afa6f055efbcb15⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1684,97778,0xcb9d2b75ed11dfd00c37faf4a377946600cb06ab6772317b600c1d55f57812b97200c91cbf60d2136fc00bfc038af68eeaef00c5efa2c0eefb12a00bd2b228ad59d34b00c305f337063fef700b717b72c81dba7900b7eedefb9935e4c00ab7770f247f9302⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨995,120238,0xbdab444e2da88ca00bdbd60c74e2bd7f00bdc945e1a94090000b96f9429be4788700b9b8ef6264dc19500b9e2bb8748095ab36afdc9d212ee95a600b33827122acbf5a00b3aa2e0615b346000c90edf9ff46656c00c33a31a131f6bd100c717d4c347178a900c1357195b31df1a00c3e60735bcb05e500bdd1607d5f52d1200c14f5ab56b386a600b9fd4174c91710900bd0c78c4bfff38800b3eff7213c74af000b1de2f6453d110000a7bae83b57de261⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨297,117528,0xb9a2e8daf59f77f00b9b3b3078489b570000000000000000000b5818dd5e383c8f00b5cff50ae72de970000000000000000000ad33ef29207afe900af71dd3cac8d6d800c3f1d7ee519aaf100bf1ce0e448dae9b00c306fea58835bd800bd1f707b7385bdd00bfd6c74cbae77b700b9bf70feca0e2a300bd55d6268cfc36f00b70232df1016ada00b936c6d62c54faf00b116ae54a001ea700ade6f0b2c64e21100a3db532051121c8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨330,115830,0xb5b18f4b8667776000000000000000000000000000000000000b1bddb69149d340000000000000000000000000000000000000a9c3d93699c32ee00bfdb32cfefd9caf00bb0fb874494b54c00bdfe56d3aef533500b9175cf424c641100bbd3929d31cc64a00b5bed4482204b9b00b95de93b6a51ae700b304e1655fa17f600b54c91987073d9d00abf28a42bf7fd3300ab0090c2442906a009fa75f6636379d5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨365,114975,0xbbd8a02fd6a575d00b70cfdb9dacef8200b9ff134542f590800b5167e43407226000b7d693e3413001000b1be15892ccc0c700b55c84a1903090900adec47e611b50b800b13850772fd05d000a74afc0e5645afe00a5cf511a0f3ec3f009b1868dd16d399e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨326,115634,0xad8da2b72c0d4c300ad9d6bb7545b0ff00ada7c9bad110d3600a9576f56dc7bbe100a99d0be6d9157bd00a9c4b5d0ab1d83e369f6a377bf9dda3800a3105da48ed8e0600a376d30cfd4996b00b7de356d2ac62a100b30d26afa65d02500b7001a060e3315300b1131e664c22be100b3cdf2f989acf3400adaed9e4369587600b146fff2e30dd8a00a9dde11fda7172e00ad0120530fbc8f300a3b587aaac6574400a178b6af8f3a7aa00976f8aa10ae9a81⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨271,116548,0xa98ba08fd9de84600a99ad82756992df0000000000000000000a5639896f39f3f900a5ad90c796c187c00000000000000000009d04145c630cc38009f455848754f22100b3dbd2250839ff100af08d586b2c62c800b1fa4df29e791c200ad0d2f5d221d4e500afc80c6b23b13dd00a9a579dececf4da00ad49a22888b906200a5df0e1ae7a0d7100a922e2764de2fdb009fec4a387e84287009db76f0f8b7f72f00939ffb351925a44⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨300,116722,0xa599323b09449ec000000000000000000000000000000000000a1985201f1d6e71000000000000000000000000000000000000998887198d01f7f00afda03d46a2497b00ab05f59925e531b00adf897fce6572e800a90ad5d597c815d00abc947e875d7cf100a5a57963f912e9300a94ff54b197360c00a1df84586ba00c600a535b1923fb1632009bb922bd602d8830099d8e41b33fe897008f75d23c74c4cdc⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨336,116813,0xabde347597e333f00a7064d3ae75208700a9fc88a1168ab8000a50ae70e8e0396400a7cb8fdddc23ceb00a1a2f3921de172500a54ca56e732482b009dc17afacedb98b00a121efe18025114009722c6f00477d560095abc010f7e16cd0089ec187f7f87130⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨295,117879,0x9d73453a6e54aa3009d8218704414aeb009d8bd5062be1e550099386a7596c97db009977f9a53540b8a00999c30bec219afe368f45fd97293af080091e24bff0b238a700934b29192eaa21100a7e4300bcc0e9e400a30670c52743e0400a5fc75259519bac00a106dfe142d837200a3c0e7cd56d7317009d927734b9d820700a13651f11741a720099b32bda468cc1f009bdad867cdedfeb0093823faae0b902f00915a73d21beb0fb0087452e8020bc781⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨238,118909,0x996ff17ce7062e200997e2f3b643670b00000000000000000009542ca65d79fbeb0095863c69c32c40300000000000000000008bd834f237a6801008f21d63ba2e7b4100a3dfa62b1119650009f0131f9d0a0e4900a1f41b1534b1b39009d0010e6447f9ad009fb8f476460adc4009988229ce0d483f009d37a3259f7235f0095b35d1f88cd4e700990c68d0709cb38008fb4daa326a7f02008d95f3072ec83ba008373606152d3b0e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨264,119047,0x957bac75429727b0000000000000000000000000000000000009172e15cfb11c480000000000000000000000000000000000008965fc043b2109d009fdb40c1840c4ae0099fa8b5f0e3896a009deffa09935956d0097f9b8f91480da1009bb8624b3d70f3a00958720b6337a60700993ce35e95077010091b3b95b9ac242a00951e33742b7e290008b8b113379a2dfa0089b8651da1c1dfd007f5355a1fc2bbf8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨289,119038,0x9bdd419e63aa9670095f985a28030c670099f21218af9d6ae0093f8c2803c67de40097b9aabee6e12cb009184b3bcd92eaae009539dd3e573fd41008d99dc611fa089400910d7402baaf30300870ae48234e37d50085959bb4c9628910079cc13e3fc38107⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨230,119968,0x8d59e07d0d16a66008d67a1accff3778008d70aa4a27e184a0089208ea20225f8600895a83979674fb300897b897d3780c4b367f374a550c17f2b0081c101d581d4a720083331f40a1825480097e1e92f39a513b0091f94d850a419d90095f16ab20d1a6ec008ff1897cd721dde0093afe51555c14ce008d76d1dbc84b88e0091263133560b9d10089907e076d75a2b008bbf8c1d3e5997c008365af6f0ce7e7c00815417cdfb5386100773e43cd95e2b3a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨180,120795,0x89591a40fe472df0089665921c228b4d0000000000000000000852dd0d16be63d000856b9c6dd1c5ae500000000000000000367bcbfb2d29dce27007f1183e18bc0e380093dcd20c6cca18a008defc251aa034d90091e9a58d0519cd6008be6475aa39a806008fa9b6de12c3ff800896f9a48f110c09008d2972e283b9f30008594f2bd8454c070087fe8aa3c6ba689007f990d789816b9c007d9765947bf72b900736fc1049cdad44⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨211,120709,0x8567083952d4921000000000000000000000000000000000000815e48169122c19000000000000000000000000000000000000795f6efae636f9f008fd92005d5622cc0089e9f3f30684d47008de7410e551c81d0087e2efa40d3f4c0008bab99dd2c9496b008571bb1c7f0660c008930f3be6df51ec00819a00787da8cb2008512d324fd45751007b783fa8f6de7d50079bcdda07809a38006f53c312e4a160d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,120502,0x8bdcceebc8d51ca0085eba58db6370750089ebdf16e6c3fe80083e5835070c2e6b0087afe820086f73e008172e465a9c916d008530db0b77beefd007d86c3341786688008105e7a7bc0526e007706cfacce0edc400758f74d2db296100069d5a4c487b5f16⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,121051,0x7d49ae8ea34678d007d563f255cd6aac007d5ea1bc4f3b44700791491b11d88fa9007949dd51788225c007967fe5799b1f8e006dbdefca63b9ed100719e53a12adb47f00731b072d024fda50087da61bdd4e705c0081e76a0620a101a0085e4c77283c1e88007fdb3e98a2c1d5a0083a1ab92afeb2d8007d642f4643dcbdd00811abfedea9734e00797aed9a4cd2a3e007bad61f0300200200734b2515b509cb1006f6ba5141029bf7005fd2fed15f932bd⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,121611,0x793c3126e0856870079486e177152abf0000000000000000000750ce3026b660f20075464bdf1e2e32600000000000000000006954c837ceb4233006d9e247b2ff940f0083c3a0a71256719007dce7c9a0c1d07b0081cbb74caafa5d2007bc1967d6f2c808007f8c3b6aa44a5c1007950de9ec6b28af007d116f85d351f4d00756c14c869753e70077c68e775ebae26006f4cc174d5ea1590065a163c586f458000573cc739d369fc1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,121577,0x7537646c5ca854b000000000000000000000000000000000000711c557bbd93f95000000000000000000000000000000000000654fd75bf7db7a1007fac3ea1c552c3d0079b694c07758a5e007db46ed8db96c890077ab37a8aa8f44d007b798348f8b8dbc007540febf42048140079062825a2ea41500715317f73cfc7960073b7dfd3abff8d80069e1af55de7d652005b5ed6a6ecd30a300000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,121771,0x7b95c89bf9fd99b00759f4a49e7ff09300799c1f6962b7cad0073927bab75e35b6007760aa853027da000712864c9bdf86720073d8c616c26ce51006d188cdfdd192f3006f5dac303b7f7060061864f04883f3830000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,123469,0x6bbdfb3410ea662006bd9639d373ba47006be8e854222d4eb006709057a4bae0990067689bd458b9c16006797ab0ade6c7f90057e2481c276acf5005d26e107ad1aaf8005d93ae78366093200777806ca4ad755800717e866fe86ed04007576213d9e491fd006f68d626da5fbc9007331f586419c0fc006bf37b417781875006f736786b51e5820067b565e4283ca0200697e6f11cf39b53005dd4013e9484e3a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,126095,0x676d0e82b3de1300067831990c66ccc30000000000000000000617eb7646b9ef24006315b5d5a40fbf80000000000000000000536b4666e7b380600593011edea4f7e5007348c4fff6799f0006d4b5fa400bc32f00713f6d7fdc4ce8a006b302566fa2cbaa006df9ca9606a1a21006791af54e7c9b6d006b2a1224a39e57400634ad938df373010065479f4557b5c520059e2978cc6628340000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,128375,0x6329ade18408bba0000000000000000000000000000000000005d4a513d10a1ef30000000000000000000000000000000000004f76990bf6fd766006f1174c88b3760d0069116feac53ea7b006d0495f73c3b9ef0065eb205869cba350069926536dcd34f3006338ee21923035e0065cf2aab3a51ded005ddba316795ee5c00610e0a5a954d31a00556b823d4f67e4c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,130399,0x69b4a8f1fbab1f10063b1947907c6893006798bc28b2ad3ee00617d507b8dfc3ec00653320f4edf6656005dd1e3e00ce59da0061526bebf85cdd90059267d5f292c015005b82dcb45b65446004bbfd2b7c332acf0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling25 : ℕ := 23484291155436285655572462904764531835572119824792164344491
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 26234551175052099057987348193710784814914308095547449756209
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 29203388922216001028117472172622116306851742068861252698043
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 32402238403878348493255807679262875530123421513949207632881
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound25
end Fast.ShareR34K0N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
