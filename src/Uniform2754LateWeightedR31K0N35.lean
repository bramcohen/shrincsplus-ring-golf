import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,35,31⟩
def factors := Factors.ofNum 5247 9686 5916

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53034380049d1d00d53034380049d1d00d53034380049d1d00d73034380049d1d00d73034380049d1d00d73034380049d1d00d93034380049d1d00d93034380049d1d00d93034380049d1d00d17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨497,65538,0xd5c1c2bc433545400d5c2811fb7a15ed0000000000000000000d7223700234e99700d724cb0c28455290000000000000000000d73e17322354f5100d751e707a01b38200d9061deac4511df00d3fd8f823073f9300d95ddb1d59f910100d55431f8ecf8b0000d9d246d6174ffc600d5c302d594d781f00db358999728cd1700d7266de3bde326b00db91b901b8ec01900d75e0708cc34c8500dba01a7be86861000cff580963342cd00000000000000000000d907a1463ecdc5a00d90811d45aa98de0000000000000000000d9540803951c16700d957146f8b3a8e70000000000000000000d973d404793734600d98b40d1352edfc00d7521f9b59498a000d72adbf0a9698eb00d7c34415aacc37800d78ef331bb3e4ef00d92c953dc7cf00700d9085e8336a887400d98e877abe3a34700d95903a9d1f19b300db00d2bc8125aae00d99996e8980359600d9ef3ba93a94bca00d1f31ca32c9e0a3⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨637,65538,0xd7189179b879fdc000000000000000000000000000000000000d5ea05220378825000000000000000000000000000000000000d39b584f1b755cb00db1ae7269e1564b00d703e87397c310300db32489cae4463d00d7176842493a08200db3d9724a00a2d100d7197dadb82c05000db2ec4b66d295c800d5f253e399af7be00d9c468b76a4ec6600d3eda940581172700d50e3a2ec7bd41400cbdd476c959f7bd000000000000000000000000000000000000d948e20b426ada6000000000000000000000000000000000000d91eefd6dc68dea000000000000000000000000000000000000d5ddeab8746a78f00d97163cba4fb79400d930e0cd326125100d99081312dc7cfd00d947ab4450e693b00d9a001f2a1e320300d949f952fdcea9500d98db228359dab200d923d9261e8eeeb00d928d0be8f651df00d71f9f6657e222e00d34fc2781df4e1900cf0eba34637d1e6⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨495,69665,0xd9731ab5dd7d03f00d920db43235e44600d9543278a871d5000d90375d824a4daa00d91ff57e546ed0500d79d2f5fd150dbd00d7ab07f757ac64e00d70ab8d73c715d200d5c780759bbf7fa00d359ee910ff9a6e00cf4327697f0dee900c95f00dd7b6a9ed⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨354,77620,0xd55d6c937645edb00d564bc10128883e00d5698933a65e99700d33cc4da396b00300d3627c3009f13aa00d377f9aa7a6d3d744cb6874f88b0a50900cf1b635e7f9636b00cf86794cefee2a200db938b77905c20b00d752cbf4309b02000db480e436cfd61600d70cda4d7a1588a00d9e14391d14b8d800d56cce9b1cd37bd00d92c8e04863a55a00d3859cb4ef059ae00d702184e48ae74b00cfc802dace36e9c00cdbc112455f898c00c5481b4f48a5e2900d55e2febe9bdeeb00d5657f68860084d00d56a4c8c19d69a600d33db6772dfadb200d3636dccfe8115900d378eb476efd18644cb72ebb55141a2f00cf1cf4fde3d2aa600cf880aec542a9dc00db0c237af374aac00d7536d6789933dc00d9b5e639309f32e00d70d5e6c63bc01200d9426d8a77deea900d56d91f3904b7cd00d7954069f0833f900d3868e51e39575d00d55ef9ca4cbbabb00cfc9947a32735d400cd20cf708c4954a00c54d601a54c54e3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨583,83246,0xd307f35939fedfc00d30d629dc37c0ee0000000000000000000cfbedeaee71ef8d00cff16cc530fc2d40000000000000000000c90f7c141ab2c3200cb58eed9f3535e500d96ec9cf6824cf000d52be3acd4d958800d9156e76d06640300d3b95e6e4d143d000d77759a5b90782b00d31126261d18ff600d5aff0d78073b7800d109719abf9487200d3570bedc66c26900cd039697071d44a00c9e044f1c24770a00c16f034eb413db70000000000000000000d30920bd69ce41800d30e92442bd62960000000000000000000cfc14a7c1622cdb00cff3ebf127f503a0000000000000000000c915044bc7fe53300cb5bb82b9555c3800d7e9cf77163154500d52d11bfca872f700d7744cdc5b6754200d3bb2a88e3b05a500d5f97e31c130b3e00d312575675941fd00d5248a7a5c05d9400d10ab75610248dc00d1d3df76346b2dd00cd05211aa7def5f00c9495d7ca18600800c16ee915e922771⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨621,86861,0xcf6de4051c31fbd000000000000000000000000000000000000cd2c5525be931ae000000000000000000000000000000000000c5b8b41b6b4a87900d71b95632959f6400d1c80f59ba87a0100d59a53771144fe500d140258bcbc561400d5072929dd5bc7400cf743544e9b2cb100d31bbbbbba43e9700cd49d8f170726f600cf9658868c7068700c7e1f722ba4b3b700c70de41fe98814000bd56ea30790829c000000000000000000000000000000000000cf7055a09e6c5f1000000000000000000000000000000000000cd2e9677f7934b7000000000000000000000000000000000000c5bff2f9ad2b49f00d57bd4a1cef417500d1cad99819066ce00d5143e2e30fafb000d1422902deeaeb000d363a6ee8fa1d2400cf76ac85b36c1c700d181e6345c8886500cd4c30fbbffbb7700cf16ab23798f6c800c7e621eeddbd46300c5759b7ff854eca00bd52580820367c3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨676,89726,0xd30883f131ffd2900cf3b63228a901a000d1733a989f6d5b400cda95b3ab3f721e00cfc6c587fa8544800cbd022019f407eb00cdca112881af94700c96cbfe69a82ab800cb1e430ff914b8d00c35b85d1255281500c16a35a6cb9e7fe00b7eff8d389a2bee⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨556,92718,0xc7e3edf0527942c00c7f45a708a46db100c7ff23d5e4033f800c51544770bc404500c548d865ce2589500c5663bd180567e944bbc55d67fae871400bf2f7ac84cec8bb00bf9b0ec7f2bc9a200cff7c6daa515de900cb8a8af28e41fb300cf52330543eaad300c9fd1fe1f2634f300cd85c75fe0f1e6400c9033e93f938a2900cb65521296d26af00c578e1e94e92cbd00c77366b91dc7b3000bfdce57d49f5fb000bdbf43f0462283400b54134a2cea30ca00c7e818d80eedaa200c7f8855846bb42800c901a75ed03bd3700c518e148edf5a3a00c54c7537b05728b00c569d8a362881dd44bbe88f6a120bec200bf3552ac536955300bfa0e6abf93963c00cfe243d141b2ac600cb8d48ba4be95fe00cf45ecd8a74327400cb00627c75bfff000cd79c7663750aa900c9055407d772d6400cb5e6e350ed8a6300c57c7ebb30c46b100c777b29938e763300bfe2bd615072c4800bdbe2b7bf56a01600b5499a5ed0aa51e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨546,95206,0xc5088402912a5cb00c5113e6bee7ba8c0000000000000000000c137327d896bd4900c16fd50b2e24ec50000000000000000000b95c3c83c65bb3100bb801ca8964f64800cd234048102e61200c7c3366be6c33fb00cb7cb823c712eff00c71b097c52e087d00c9aade986f66d5600c51753eb1cbb05400c7840a62d495e8800c195a936095465100c3bbdc409bb9bd000bd1959671414e3f00bb17d05dbb162e500b17e709206e58810000000000000000000c512cec059b3aa200c51b957fbe88a7e0000000000000000000c148ad52e2ea46400c1819a0533c2b0f0000000000000000044b9baff149c3925600bba27bb6306d3e500cfe9fe353cb906d00c7d1921368e27d200cf404185587d55e00c72462db2346ff600cd6713ae89f5a8b00c521b366781bd3c00cb466a1c9282f9c00c1a79d3c832f5bb00c7755e8df8fe85900bd2b15ec728b0ce00bdd6c05cb0afe1000b1b9f5d3785d91c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1218,96350,0xc126c1b0fe3b590000000000000000000000000000000000000bd7c448265f2b8d000000000000000000000000000000000000b713b17e3daf9df00c941a0a231ada1000c3efc5e13f4a0f100c7a01785208efd500c334048e2c34c5300c5cf6cf5f98825700c12e64273d521f400c3a737d5266c3d700bdb4c29f21bbe5800bff33c56d19443500b910b93eb0b0f2600b730bbc10ddd73800ad750066f3f84dc000000000000000000000000000000000000c13cddd2cd6c557000000000000000000000000000000000000bda4443f3e27301000000000000000000000000000000000000b7776eb08d3cffc00cd0e8c776f79e5d00c506db16062c61900cb5e02c8e41b47f00c347cac9169210e00c985d3d0091f1e300c144aeb21bf9dfa00c764015f348a1cf00bddddb3d6aae3d100c3a3f349a7db8f800b93fb85f46cab6900bb00566fad01c0300af077a9b1d67ff5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1370,96787,0xc925fe63749fb1300c126aca69858a0500c77a8e43203aaf100bf6f0ae483d0eb000c5a2b04e08213de00bd6a937e80c010400c377fdba76b960200bb02cd62e1ff48300bfa4993ad0821fe00b52e041fbff499e00b5f142b066b6cd000a9f2aafdaa86c5a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨796,116337,0xbb58812f8f98d0200bb65fd604a48a2600bb6ed8ad0f39ce800b74babdb33f682500b787b99216da74c00b7a9f14daab4a6844af179dc8fde756700b15214cfa58e61c00b1c9d816fe43b3d00c57ed3002a4aa7e00bfc6719c63bc13300c39a3054a627c9600bdd2283333f2db300c1765b2e7a94c4d00bb74e15f4ae82ab00bf14ee3fa37119e00b7bfa7ea68e7b2400b9f91e27551300800b30991e969ebafe00b12951e14f857fb00a72c99181de5618⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨291,113720,0xb76bdaaf9b8ca8e00b778f71e6b2976b0000000000000000000b378f06441befe600b3bb96eb04efb520000000000000000000ab77fe48105be3900ad9de056b29c47200c1789b417c558c200bbbb0aebff0120400bf9cd9ff30bc66100b9d1d7e2800034e00bd849b1149635f200b7821fa62df1bf900bb2e3d1d178828c00b3e8159c3ae27ba00b733a591bfe00e100af325ddb69795e300ad3d970284a322400a34a4338b1ff1c1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨319,112047,0xb393b9fd000af05000000000000000000000000000000000000afcc84dad0255c5000000000000000000000000000000000000a91bae60a399e2b00bd836338279aa7e00b7c77481d7ceae300bbafb0d4814327600b5e7da80ebd22dd00b99f76626ca5af800b39eaad29b94f4600b74b5fe9f5eb5eb00b107c5faecc0d0400b35968fdf95f61c00ab1efccc559fa8400a95b5133fe86457009f33d2bea28909c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨350,111336,0xb99ebc0fcdb664400b3e536e1255c45100b7d09b06b050eee00b3051f7e6885ac800b5bfde1dd138cd200afba98f317e7ac300b35f8558df116f300ad09a71887b95ab00af55e0db6cc5a0200a5a9c03dbf53a2200a54aa4a305eb6a70099ddc7470044ddc⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,112177,0xaba614cc50c0cf400abb5be36af5b71b00abc0077ba86dbdd00a78d6ad560a07aa00a7d88c15e0a41d700a901ad770b2125f449f0cf2804454efb00a16cb4e8b11c97300a1f0803aa01284d00b5c169935c3d0f500b103e002e3d0dc300b3f1b0d549c397700af1391d1e63d2d200b1d4dab5d0c443c00abc7098309661b100af5f6e8d3fadb4d00a90f42828993cca00ab307a1f07fbda400a320947ca16a46f00a12b0a2afe697a6009733467bba51f5c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨269,113251,0xa7bd176faf391d700a7ccd3b243c15960000000000000000000a3b6b2ba632c6c500a504569a0fcecb000000000000000000009b91b694d6fd5c0009dc4719403836a800b1dc7798115313200ad10559e83c108d00b1059de5ce6482200ab1e8fc27b7f28000adeb148dd48a18700a7d7cf45257999c00ab7696da5b2c44d00a51fb9ab7ee22a500a768ff3aadfc7ea009f4ef27e76ee878009d64ed0f037c40200936684b711411e5⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨289,113529,0xa3e69b526f45cc7000000000000000000000000000000000000a1087b26e0ba1680000000000000000000000000000000000009938028c859e38d00adf84b3aec2fbb900a91e18187e0392f00ad14bcb13ea254a00a72d5a4182b9c0d00ab04f8e1b22300100a3f3deaf73257d300a793bce9386fe2e00a13111769fe01cd00a392421acdf10be009b3cddd423917d000999135d191624b0008f56ad1ca17cc9a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨311,113683,0xab0dd0be6c2c49000a52fde853017b7300a927a3c6c78e77000a33f8053103516500a715c136a68096100a1071cf8aab709d00a3a6ef96cd7a1a1009d306502f5b27c6009f8e2205e5f54170095db9a73d3255050095850b6ba62385c008b0fb93637ffa6f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨264,114729,0x9bf1c184c90217e009d023041ccfef75009d084dab8e6f02c0097c9d89a478b71800990ff761d96e9890099287de778e18ed448f3c861bb83dac700919fb6beb90a45300931978595590c4a00a7217a8f03ee84100a1425f77dbc012200a5394a4e105d4e7009f4dd291380740800a31fe51d3c63bc1009d0c782cf4a904a009fa48a06a846f850099380e077261468009b6465ba09fda3000934685a1a2ee54300916981b1e251e7b00876eb84fe5a87a4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨219,115657,0x99064090ca11bf500990f8f3234067d1000000000000000000093fcd24bad4334800952d7a09ada7cbe00000000000000000008be271bdf5fe6a2008f0664c305ee2cd00a32fbef0909f5eb009d4efa94d0a73f800a146a47db91717a009b5915bbde0cbaa009f2c1b81bd215ef0099160e62358860f009bc0a1dedef466e00954cebaa3e47f710097a9887f3482e1f008f80a1ee031623b008db8fe90531f0cd0083b3207fa2a705d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨241,115668,0x951f97d99278297000000000000000000000000000000000000913532b40482f48000000000000000000000000000000000000897a29035f74fce009f3f64d1525a9df00995e602429dd586009d582d99cc46c5500976a63d02880e1a009b3ed8137b4ecc30095276c0fcf9f43b0097e579a779a2652009163ee854b348e70093deb61e7f95dc7008b73c94a18058d40089f4a3acbf19cc0007fa6c7424893c33⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115557,0x9b54e1b374fce69009573f27be0658b000996fa1f609c46ef0093810bb98e3a3680097545b53f2789a6009138d3d81116575009500112ae65cad3008d6760e02a8cd76008fe0632aefb1fd40087216c586e274590085d826850f25b06007b475b5a3fe444a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116139,0x8d256572625c8d9008d2ffe7737219c5008d3710ff82accf800890daa2803d8e5100893eadfea9e3abf00895a638c134f501007f0de27e5de85740081d4734d3e3bb5200833dc5994f20c6f009764f4639826cb8009184099972ed83100957d2ad3d7626aa008f8c7a92193b96a00935a2c4b46ab25d008d3bbffd4620938008ff476f911622a200896bcd7ffd8370b008ba565411baa7e4008372c2ce7c37c13007fe8e3ef86bc789007199e5dce5a0ec0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116738,0x8925a6e751a59fb008930511d0aa3359000000000000000000085126ad11d128db008548622c1eafc8e000000000000000000079a875f56a2f3ac007dd7d87ec6d13df0093638fbe09fbd6f008d812adddae844b009179f390b3d197d008b881100032ddb3008f56fa5116b731d008937a98280301c4008bf824e0338ae7d00856bde07bc1c07d0087cb7fb2d7c0945007f776f943161aad007755a11797304e500694cb86b486bd8c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116787,0x852c3f56f3174a7000000000000000000000000000000000000812a4ffb16dc93900000000000000000000000000000000000075a3840ae33c6f6008f601c0da6cf30e00897d57c4ce9b313008d7659ad42abf2a0087847999662b29c008b54434bb5b6f05008534e24ad36c34a0087f50f7ac94bbce00815ed36209febc60083c59f6a79364ef007b12920f08c5e60006d5ecf336e52daf00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117142,0x8b5b4c3235387e0008577a43b030bdc500896f46a3e705bba00837bdd3e29542940087492f360067ace008126cc4ef4a3d950083d143bd69f04ee007d2af74a7f87fba007f6e3c8f63764bc0071e78dc03c5d78d0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119028,0x7bc87989a84eb80007be3bc2d07d10e7007bf32b80e3b035400771ef8c42861730007784d56250286b50077b6fb6453696b200692d388a75a4d53006d70590dc45ea53006df842271a66d9500874d18ccb8c444a008165ce3b9553ce10085583902ff45bd6007f5f2d7bea02b5a008325cbfb7f7a0a6007bfdafdba0f0db0007f761e107fe85ed0077d6a9d3a89ee87007998f8ced893d39006f244dce0bff4990000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121869,0x777c3f31dd32f170077928206fd89a2e000000000000000000071a814e3d5c91620073307124ed37824000000000000000000063c5c8deb97572900697bd42d083f21100832b3fe86d69c04007d3e278a300d77400812d185b1be700b007b2ecfb6e9d274a007def8c519495f050077a13e65f6ce4bf007b30d43b17341d50073694f0ff68fdb80075646b25540393a006b2d6a28320747f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124308,0x733ae7eda236b420000000000000000000000000000000000006d7622b927559f30000000000000000000000000000000000005fd3edb5a2a21c3007dfc57e579c058a00790bdf72f4fd0f5007bf4b41ac5b72350075f1edd646e62b20079910f8ac49f7d800734a837fb12f81d0075e18b4862979f5006f0933b953d64fe00712ad7f40acc25a0065c6139db2454d40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126360,0x799d31990ed5f290073b04bb183f9ee700778f8aba61d9681007189496beaac6d100753770715feea84006df50bd10bd10ef0071666a698ae02f40069524fef57a17e1006bb1d92676e4533005d17b2ec7ff82080000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 16042176078747077158233455794475568389459010922763830411117130

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
