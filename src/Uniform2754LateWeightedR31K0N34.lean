import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,34,31⟩
def factors := Factors.ofNum 5280 9807 5956

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53401118816ba600d53401118816ba600d53401118816ba600d73401118816ba600d73401118816ba600d73401118816ba600d93401118816ba600d93401118816ba600d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨523,65538,0xd5c129259d816dd00d5c1e78911ed8760000000000000000000d721cdaf8af44ae00d72461bb8feb0400000000000000000000d73d7e360abf56000d7514e0b878599100d905c541a17044f00d3fce44c377f97200d95d64de734fca000d553bfb398df29100d9d1a80420cb6da00d5c2693eef23aa900db351ce657f5a8100d72604932588d8100db911be4c16475e00d75d6e0cb39f29300db9f160a015427800cfe57a01f5039ee0000000000000000000d90aa2c28c7453700d90b14b89c583820000000000000000000d957e1cc399164000d95af7f7fd22a0e0000000000000000000d977e290bb9016700d98f9a4756c78f800d755e51fdf8f66100d72e45d4e55a68300d7c84cd02fe0a6800d79381bbd3d74b700d92feecdaef6b4500d90b625cb42d6bc00d992f406256384800d95ced6203076a600db03a177f35215800d99e1e37be0ac9c00d9f4174a667e0fd00d1e8e0752f42817⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨667,65538,0xd7179b6101992bf000000000000000000000000000000000000d5e7e70397b2507000000000000000000000000000000000000d3970bd3c04f31a00db1a15947306a4900d70326a340d98fe00db315ae42b948f800d7168c7bc62cc2000db3c8aa0229729b00d718874792958a500db2d96ea36b043f00d5f033176457c7200d9c1cc0a6d5b55100d3e93fee346a8de00d50483203174d2100cbc5edaf99f01de000000000000000000000000000000000000d94befbb9885c43000000000000000000000000000000000000d92158620308b94000000000000000000000000000000000000d5df06f90eeee3000d974ec9ceb5598800d933ddba4efeed200d9944854aeeb26800d94ad3bd0d3b38a00d9a3d202737cc3600d94d0a23c5e763500d9911bcea10291800d9264fcbacfb93f00d92ace3684bcd8100d720b7e48d0f02100d347ae4e7b7e1b000cf04d28f12d7fd1⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨503,69691,0xd975e567bf0249a00d923072a5d7ac0100d956965c096a33900d9054215e2953df00d921bcfde8ce99100d79f968724ae0fd00d7acfdee5301d6800d70ba09312deade00d5c7cfc36752c1500d3581de1745b89500cf376dd77fbbabf00c94fcb085112b96⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨365,77677,0xd55dc82d322ac3800d565228c17b62bb00d569f6d59f8c52000d33ba8d1ff46a0f00d36180ec922e8d600d3771112cf9f04042cb5ea151951c14900cf182964cb8b77000cf82af7a71e83ef00db955163d7aabfd00d754329b1a1209e00db493247ad222ba00d70daebd0c9a86400d9e23f3d83b58cb00d56d411bd21da0d00d92c72c8b2448c800d384bff65b4613a00d700b760f7676b100cfc3e0ff3c647f600cdab29297c16b4900c53cd4978e6c09e00d55e9689d6f7e3c00d565f0e8bc834bf00d56ac532445972400d33ca79c3a60cd300d3627fb6cd48b9b00d3780fdd0ab930542cb699b05f6055f000cf19ceb429e43e300cf8454c9d04106300db10b1f3beddfa900d754dd3da5c911d00d9bcf1b29531d6700d70e3a62bf1a8bb00d94727fb38e187000d56e0f7876eac1100d79a3c79edd477200d385bec096603fe00d56196992c617c100cfc5864e9abd46900cd19645a20acb7700c54014e87f752c3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨594,83328,0xd306f737bbae40800d30c699ee018d1f0000000000000000000cfbb330ae51899b00cfedc037be020080000000000000000000c907408cade5e3700cb535c9e790e4db00d96ee80836fd51000d52be02e9513bee00d9153266d54087500d3b8c484324469000d7766541d30585e00d3102f615dcf32f00d5adc599aa63f6400d1079ba3acd5ed900d353e3014ff0f0800cd002e78ee7c12d00c9cfcb74371725e00c1618a5f3eaec130000000000000000000d30835c9478d76600d30daa9340412520000000000000000000cfbdc3b1d9fb71300cff0654beac0cfb0000000000000000000c90d1d983c49a3f00cb5647ba4ebebff00d7f01f9614d44aa00d52d1ed6669ea7f00d778aae6be64aa200d3baaa351a0be9100d5fe90b994979f800d31171f5e55b97100d526c1494893e3600d108f4a8e65382d00d1d57b39e1afa6300cd01cbbcb36e01f00c941db52de1c74800c161d608cc89094⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨633,86953,0xcf6af4249a29c23000000000000000000000000000000000000cd28b27b6b5bf1f000000000000000000000000000000000000c5aa4cb88cd7e9200d71a7307a8d594a00d1c60d0e758951a00d5982fe26528bd400d13e4d76e0900b300d505575e26ffcdc00cf7142aa546934500d31918d8eb117b200cd461e0c93f3cfc00cf90ebaae70e38f00c7d8588d3e59e3600c70394c3736d1b300bd4647c8a5a8416000000000000000000000000000000000000cf6d8a45d1645c7000000000000000000000000000000000000cd2b18ecefbd68f000000000000000000000000000000000000c5b25ed116409df00d57f10f680437a500d1c8fe34420b7aa00d51643488a1c70800d1406db7a1da9d900d365a5628ab973300cf73dec30ed889000d183259cd402f7000cd489c873a0726900cf1673fd7582eb000c7dceb3a66d573b00c56bc4fd7e24fd400bd4477692a5ce53⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨691,89820,0xd309a31935e393800cf38d4bc4f98d9900d1745afd0cd0d7900cda5592f2a0f9f400cfc75ab8f478c4800cbcabf189ed479f00cdc974e6214300e00c967120b82ebbf900cb1c5f1c3b7b71100c350410115ed87400c15d6720ce8128f00b7d4064fa5d7e7b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨570,92818,0xc7dbd7633a25aef00c7ec13182198b1600c7f6bc718b4984c00c50ecb8660e8c2400c54191df91f0be100c55e8027a80c2af42bbb07394b0dad2a00bf2453c7882de1400bf8c6ac38abc68200cff1d1a4e59938d00cb85b4a0cd4a59b00cf4dc4059339b3300c9f62147cd6e91300cd7fe5f9785e5fa00c7fdffee500ab5900cb5ec249e62d42100c570dbea6675aa500c76984f8d2e6f6600bfcc1ef0a860f8200bda7b7909ff079e00b52ebe3c5647fd900c7dfee2236ecccc00c7f029d71e5fcf400c7fad3308810a2a00c51254134dbad9500c5451a6c7ec2d5200c56208b494de42142bbd2761df08f77500bf29f740082737c00bf920e3c0ab5bea00cfe0c885652c53900cb886634de147de00cf4482ed3a0e3bc00c9f9b5d0cc7aa5d00cd776680ddb9e5000c9010b56a668e9b00cb5b1a5eacd53c100c57464775347c1700c771398ef5c506b00bfd1c269285a4eb00bdaaa2f9337a38e00b536a831a2df210⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨552,95328,0xc502a562a17944d00c50b3e8c89089c80000000000000000000c12dd1f2c1170c500c165668612f0f5a0000000000000000000b94aea4d3ebde1600bb7054c384ed06c00cd1e80e74a3f3c000c7bb9fa71a1b75200cb75eef743b462400c715c6451dcb83e00c9a23e813a0167e00c5113cfc51244f900c77ab9174b9da6400c18a87d6a8e5fc900c3add05fa01100000bd0e70932afbdc500bb084a8e240896400b16714b5c6fb8200000000000000000000c50ca029002aa7700c515456d43793aa0000000000000000000c13eb431d15acb500c1769149ceff8050000000000000000042b9a669c77f8ae9800bb91359207ab8b400cfe63cd4884a01500c7c99478cf437f400cf3d4f339a57c5a00c71edb2c02da79c00cd62e9023074c9800c51b4c1befa18f600cb415fa8208e5ac00c19be09ede711f400c76cba5de517ed100bd1f6908240cc4600bdc08a47ebb772a00b19e99387ce6f35⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1232,96496,0xc11e8ec54a64aa7000000000000000000000000000000000000bd6edd8b3a4a79e000000000000000000000000000000000000b70501e538ef4b700c93ac2581bd025400c3e4e11f50825a100c79677fdec361f500c32c9e20efd19e700c5c376cca8efab200c1260c59f64bf9e00c39a9cb274c6f9300bda61fb3d0d9b1300bfe0feafded8e7400b9048c2b469b39400b71e2d75fc4731300ad5c05d117005e3000000000000000000000000000000000000c133d8f50202f6e000000000000000000000000000000000000bd953046af8e07d000000000000000000000000000000000000b7641fe5990548400cd0b18823c39f4400c500e9c9c44242b00cb58eafa5cbd3d600c33fb60d6662ad900c97f1983532ac0200c13b839882fba4c00c75c6f0ffed007f00bdcd8262d1a6ab600c398289ec51e16d00b931284193ea63900b9e5af3754fef2b00adeab8dbef989f9⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1391,96948,0xc9209b542e5da6400c11e452f2a5831d00c772e41bfc9c7e700bf63c2858c53cb100c59906c7ef6ff7300bd5e0eed2dd1db500c36dc7f66ad2a2a00b9f05755b99ebeb00bf964fb27174f2600b51d5b4d6a9fce400b5d40305c9520e400a9cbcc130f8f32b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨810,117079,0xbb4fd43ec64e37800bb5d1888691709900bb65cf1e10220ef00b73f356fee2d95000b779859c913c2bd00b79abf7b4f7a90d42af04de511f7eb5500b13fa221a36fc0100b1b1806875f7e2100c57e214cf56adad00bfc2907f207916800c396b8f991f28e600bdcae9d314336c900c1703fcfb04fd0700bb6bbeccbda6e8000bf0dd6cd50fee3400b7afd5007831ccb00b9e58e80a5f20b200b1f7309eb61615d00b1143cc2134f5ca00a7141fcb34e00fe⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨290,114371,0xb75ffdcf8579c7700b76cd18ee2673110000000000000000000b36811678e6565f00b3a88ef1dfce55e0000000000000000000ab5d50035e8b8fa00ad8568b4dcad9c700c17486663f9c89300bbb34873fca3b3500bf95ea383b661f900b9c6be6d7505f2500bd7b505597f1d0800b775c7a1d7ab9ed00bb247b04326114c00b3d39e674abc3b200b7262e594bbf57500af21119f119271800ad259297b5b756700a32e60f210debc4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨318,112646,0xb383e1e02f0d0b0000000000000000000000000000000000000afb5705d5bc5504000000000000000000000000000000000000a906b25c458f3b400bd7bf480daa6b3800b7bbca458adb26c00bba50617e87482400b5d883e011b14e900b9927b1e949da5b00b38e85fda4a193900b73e7e5a31b3f6a00aff60ebbcc6794400b34883d1947342a00ab0cf5f3772801600a93fadeaf8fa965009f17f64bc03337c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨350,111898,0xb993a1dd14f753c00b3d534ac87e3abc00b7c1c4a7d9f3d0500b1f62cf67cf26cb00b5aed665170935500afa67b9d498050300b34f9ef689ff72f00abf60f836f7e8eb00af43037c8200e9700a58917f91a5906300a52e17a7c035fcb0099a93ba86907f3b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,112721,0xab8fecab529cb1800ab9edfdebc6abd200aba8b17752819f900a774299782685e900a7bb282e537085b00a7e39bd05b535a5429de76f46176aceb00a14ef8c9d38624400a1c8a820d3db73800b5b245a6117010c00aff311201d2e11600b3de7249cd911cb00af072694c879cc800b1bfe9f24d36ce600abaf61f65606de300af4d17273c01a3300a7fd4720913fde400ab1cc428752365100a3099080f51d5d600a10d47e8fcd231900971246e07d3c9e8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨267,113796,0xa7a2c8787c0c2c700a7b1bc0ce0b68940000000000000000000a39788b3f2a96a600a3e4baa636155e800000000000000000009b6a97b4a6e4f09009d9d929a3ba0e2700b1c940499ded5e700ad03b4305c3dea900aff38deee1c053c00ab0fc59e36c398400add1eae69517bc100a7bc2bd9a809b7100ab6095cdbc678a800a50c2878eaa8fe800a74fa2a0b4c5ca9009f33018d031fc75009d40c1ae2fb4dd700933ee9b43b7d0f1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨287,114079,0xa3c6b4e06d120540000000000000000000000000000000000009fe86d9862beceb0000000000000000000000000000000000009918bb23c283aeb00ade08a7c5787f8200a90ee90773a5a8f00ad0656e85d4aaac00a71bc8310e51bda00a9ebac8373d217800a3d33e699d7eb9b00a7795e1243cc2f400a11a4a99b60cf1900a373dcf14f9f7ae009b207d4fb7decfd009966e4b863ea4a3008f2ec4f7c47c887⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨310,114232,0xa9fe82018cf3c3c00a51daf06322976c00a9163f00605f69000a32abb4d183da5000a703c91fa0f67e0009fe869ef500e0ff00a3888c85a44effa009d178a63a22bb65009f6d877049535f30095aaa11d9041ab10095595e82dea17bb0089d5f91aec838a8⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨262,115280,0x9bca5f90313f597009bdba8057470c55009be701e0f9a86a90097a093f84e8e1d30097efa2b3fb7d14b00990e573a81379e9428f16cec423ab6df009172debc7b433960091f6efaaf0a805300a70fe3eab46e11900a12ce9f87d5c97100a524be07c7d33bc009f35e2587ac78a800a30b4ff695483c5009beebd9ebc7930d009f8350e320f453c00991ca20c1da2904009b43d0c4a81c544009323e181f15905500913c66d6e06a33800873df8af57bca69⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨215,116214,0x97df780c7947ef40097f0a97dbbc2ad6000000000000000000093cb2156662d3bd009510a1e55531c6a00000000000000000008ba7539f34daaf8008dd1d2f97f4557200a31b38d9ffa71fc009d366d623d0777b00a12f0076ebb98c8009b3e06203b95fcd009f149e5603051230097fcaa432cc6f15009b9a30dce5f464f00952d68f8523dcad0097803b84d8d524f008f565f2e134d85d008d81175c72d1893008377d7bfbaed4a6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨239,116227,0x950503b4f5ef10100000000000000000000000000000000000091153fb997aac8b000000000000000000000000000000000000894a9935e58cd73009f27934b4297d9e009942491111a9706009d3cdd46493e29f00974b7cf06904d21009b23ad535b785f000950c34d63f4eebb0097b89e32c84be3200913fd906cf944df0093ada41c3c869e5008b48a19d1c8c51e0089b29915a1a4f24007f6a9a2af2157b8⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116113,0x9b3912c9c5f99740095538f1cf3123a100994fe8fbcab79d000935d9670529f2fa0097350ace025a236009119eb67dac7f910093cd6cd603cea05008d40699c1ac36cb008fac13b0327775b0085f85db6526910300859719a8c574d04007b14916d922a1d4⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116694,0x8d067a18a4cafe7008d1007104a76d96008d1666b641f167c0087dcf9362a761af00891a2fef698eb43008932e45d1bf7273007dd0158e9e868310081969dd1877d7680083141adcb2a53f9009745944614e479d00915fd05d98f551d009559e43ea94b5e0008f657fcbaac5d8d0093382b0de06892f008d1a9f3d952080b008fbfb2bcefd0bd20089426af5a3e75a9008b7410e04b6137f00834246a12a7b4f9007f9e6795d2cd45500714fc6690833db5⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117290,0x89052e08c564a7000890ebf7043230c8000000000000000000083e2693d5a546010085212c2c053b7960000000000000000000796b6917f60d041007d99145c02641e700934253adb27cf3e008d5b15598e73b92009154e66990ae1c0008b5f650ebdf06f5008f3375c56ca457e00891556ba096b702008bc07aa2aefaf56008540b74f83d1f1700879419609c6d816007f45f5e2ecc5c3900771a046243f890100690a247c6ee1720⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117328,0x8509b173f9815ac000000000000000000000000000000000000810540df01fe2ca000000000000000000000000000000000000756702729b78a8c008f3d51cfcd474fe008955a0ff870834d008d4fb61e5b12b4d00875a339371df3e1008b2f5b7f7ee4ef80085116866e4f513f0087bb951051c495e008133cc9ec9ee52000838de00f7c58eaf0079dc0af252b5639006d1a07626949a2a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117661,0x8b374a2c164085f00854ebae23e18b2f008947ac949a247be008350d6104246fb50087241b8ce69c0b7008103ca4c60691c500839a499b6c677fa007d0547d18733b13007f408ca2045ab7d0071a13c05a9179cf0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119519,0x7b90bce8fe1865c007ba8c2d2403b56b007bb65cebc3050f30075f46f7a7b464f80077533d54dd7b77a00777f111338463c3006901c6b26ef2fec006d3b38b59e5a1aa006daf87a4d8b4ff5008729306564224e400813d68f924a3baa008531cd756deeab2007f3620adfb27cec008303b9900b4fecb007bbfa18d91ebe5f007f48e2976403c7100779ac12b2653c9c007964df70bc2030e006df44a64ee634c30000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122330,0x774d05a3bc8ec9800776099812928472000000000000000000071708df7ca7ed39007308fb855880ad80000000000000000000638455fb3d3fdbf0069450becfc441ec00830a06fb7545ba5007d1941a9e381c8600810aa0757060b09007b0a9aaf72dd289007db4e57f099e84f00776d8eef7266436007b0b693235271c200733aa68681e293900753642d639169c0006b01f12836cb04c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124748,0x731332f1ca0f4240000000000000000000000000000000000006d44273f72fe34f0000000000000000000000000000000000005f907097814163c007dc2a3a2c2cc4460077d85487630ac31007bba3e7955ae83f0075b54f5d71a1dad007960c2878bf15e2007320e68c94b95980075a57476f770d79006dcc8b455b29d8f00710385f847c63c900658495f266026730000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126797,0x796d652c7b2cf5b00737c34c2040a7040077600d1158832b700715895fbe270dfd00751145c66261340006db4da55a98c506007138e0cb7b05ad30069248b952eb1da0006b7813e714e2dc9005bdeb77338ef18f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 12953057973812129230338032960758376851012396041153516093761927

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
