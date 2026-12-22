import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,60,30⟩
def factors := Factors.ofNum 4280 5233 4452

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d348b37b4161ca100d348b37b4161ca10000000000000000000d548b37b4161ca100d548b37b4161ca10000000000000000000d748b37b4161ca100d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨55,65538,0xd5d09cfdadd4efa000000000000000000000000000000000000d72e99d6f96cf19000000000000000000000000000000000000d760ae4aebda1c600d90e390b662bb0100d50699793d4339800d968adf112d3b2300d55ea547bea58cc00d9e0e0dcb0859a200d5d11eb38b0b12c00db3faadab0bfd5f00d7303cae8f0ac5b00dba0e865b8e889600d76cce4c17f3ac800dbbb4b797a522a200d1d09d8d09d7f98000000000000000000000000000000000000d7247003b4c08d6000000000000000000000000000000000000d77cb0fb5643279000000000000000000000000000000000000d7ba9152a63a52200d578a6c857dbd2700d54ac456a279cd700d5f6b0e8686c51400d5b990372da9aac00d74ef6c2667c5c100d724c2df69378a800d7bcbd971333f2000d77ec816e3d91b600d92016383ca065800d7ca0ef625a1bad00d91e816735cd56000d1faaa569fa454e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨156,65538,0xd7a07e16865cfbc00d757d050d5ce89500d7c503b1ece481300d772fce660932e600d7d99a027c54e4d00d778b72278a5e4600d7cb531dc93533a00d7540118d9051c200d76678ab193c80200d5727faba80907f00d35bfbcda8cd98300cf65ade5b0dc1de⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69066,0xd5eaf05d4005b2e00d5f19aaa271dd6500d5f5fb505f97ceb00d52817793c2a3b800d540218cb226db000d54dd40ee2f1d1e00cf5894147dfb1ba00d17f9a3ace61b4900d1f24aff6cd2cdd00db85c005d58b27300d755016b5cc0a0100db67df8fea68caa00d7360cf3a0e7fe800db34d5907f5d70400d5f8f6ce08bb03e00d9d5e7db342e9c100d5568529a98521200d90e5bba53aeb7b00d31c3e041da19ef00d358faae9a5c1f000c9654335dfaced200d5e7fffda2b9d0d00d5eeaa4a89d1f4300d5f30af0c24bec900d525df444a9d34900d53de957c099d3f00d54b9bd9f164cae00cf4e58497327c3100d17a7c5548f808400d1ed2d19e76921700d91599df2000c0c00d7532772cf02e6100d9011709a5892ba00d73456e8b45001700d7ba7e795585d1f00d5f6066e6b6f21d00d751f592e83c0d200d5544cf4b7f81a100d585645ec2bc1fe00d319af115aecc8c00cfcb3358761eeb100c94fdae67caada6⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨608,76316,0xd3e26fe02af90e000d3e9628478cb4150000000000000000000d1f978de192607000d3109f7d4cc20cf0000000000000000000cbf150b9bbba83d00cdf44f9fd84a9e300d9fa3e1b645e57900d5ab8d2f70d005c00d9a4bcf883f454700d55c0d5bf96b3a200d93fd5b90637e9f00d3ee2c950db241700d7a87cbc1767d7600d31daedc2213e2d00d598b6266ba427200cf5f0358e54cc3500cddf680313db4be00c5a621ea2e1a8100000000000000000000d3dbd13b1c12a1800d3e2bb2c652d8180000000000000000000d1f030552dedab400d30be47200ede290000000000000000000cbcbbbacb87368100cddff1a0ea22d5100d76b077955f63c500d5a69e55276859a00d72ee0a63b8f20200d557d61e83563c600d5cdd5a66d253e200d3e77f4fb96137100d533d491e85650a00d318e55ccc05f9900d32945ff371e9fb00cf5458e2be3736a00cb507688dc9be7c00c557095ea5f54c2⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨486,81547,0xd18e34f0c14cb6b000000000000000000000000000000000000cf7bc961564b6ec000000000000000000000000000000000000c99e225c46d0f9b00d7f78a7c55c77f300d39ef974535bb7900d7864679c780a4100d339ab34674bc8000d7108ac585276d600d193631c4a0781c00d5457fea1fd13c700cf96ec05693902400d30c1a6ef54a8b000cb7478b5880447500cb1fcf2df1f585000c1a0834ad9b5053000000000000000000000000000000000000d184265fff61d8b000000000000000000000000000000000000cf6e84bef6f8b7d000000000000000000000000000000000000c96f8b7a803045f00d56abc6191a213800d396cd88757854a00d51a6a2ca81051600d332f3641d0b63200d38bc785b0e6ba200d1894577bd61c3f00d1db4edd2a1419800cf895a95512f57000cf89a0a759a0e0200cb5a843dce85f7a00c797ff82e19e83100c14fca6e48893aa⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨441,85782,0xd32f42273eec38400d148902d7aed1d200d1bfb1bdb29c58900cfd2a48df9c133700d124b259c48250700cf11a4ba546c7e800cf40703db36b8de00cbdc8f53d68362800cbc8f407f0c7b2700c722da89c89309600c3c7d3e4058bd3500bd12b6c9572223f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨304,89626,0xcb3eed70d1f867700cb489c54a161e7800cb4ef86501f15bc00c799f18fb58d30a00c7dd550641279a700c901dd561c0325276bfc3143f586531100c30f0d82fd03f0b00c36916adef12a9400d3255758a944ca400cdd1b72ba71d8cf00d198d87aaf4504300cd392030e83a96500cfef60a90011ed900cb534d9569912be00cde6468b941badc00c90e0c1b873bc4700cb20261c9da5a0500c3a030f640b59ae00c1e6000c2cc5e0300b98c6a29b02656200cb3fb6551170a1500cb496538e0da21500cb4fc149416995900c79b6573178d20a00c7dec8e9a3278a600c9029747cd031d276bfcbbd3712f668f00c3107880eb312b700c36a81abdd3fe3f00d17b3e9a0c3c65300cdd2aeb59cf199a00d109e9a34d58fdf00cd39c922cc3bfff00cf43e1977b8298600cb541679a90965b00cd413e1dd2acaf500c90ec60d383bbc600c985f04d16959b700c3a19bf42ee2d5900c1452e43c8eb5d600b9906fb6fb086d7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨417,92490,0xc78047acad3d3b500c78b596355b09ef0000000000000000000c3ff0b18e1ec0d600c5266e53e7f5c3d0000000000000000000bd7aa1913531d4e00bf72fd8c21a147e00cf7944bc68d756600cb27ac144c8177900cdfda613db64f5c00c980e6bf6f98d1200cd2b47ac3b5f43900c7930d7e30e60c600cb227ddf6797c1d00c5405b33ac3992e00c774f45b3c6954500c105d5f71b39c0a00bf4fa2f050d39bf00b705687b88a9e9d0000000000000000000c781f0dfae52eb500c78d073b9d077030000000000000000000c500ab73b2a553c00c527a32369c0b470000000000000000000bd7952568addd0c00bf741c203e8eb8b00cde8d5bc199701c00cb28e92e53cebbd00cd4c3fd57c220b300c982822dd52ded600cb87fc5f0441faa00c794be80b6e1d9400c97f8b1f8f7232300c5419978d5deb3800c5f302dd020351500c1068777d92c73400bdc44ffe51c075900b5f425aebba29a2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨460,93732,0xc3d601bdf85fd36000000000000000000000000000000000000c152e0f0145b983000000000000000000000000000000000000bb42065f6e95e5e00cbcbcd51243fb2500c7666018f0c8d7500cb33049d5bd064000c5cd98e0794a38a00c965d03af0b6dea00c3e0754fbe5d6de00c75c148ad23346400c17bd011572797c00c3c700e89e52bb800bd195895fdc017800bb9aba7ad72edda00b32a7965bcae65e000000000000000000000000000000000000c3e1b94fca38e5e000000000000000000000000000000000000c15cf87171dd317000000000000000000000000000000000000bb541122cb3483300cf05cf5427a7d4d00c76e9dbae05281000cd5da15952f6a8600c5d839d816ee78500cb9779c99eefc0300c3ec356ced55c7c00c98c6444b6aff4100c186013a3f3949700c70313e073c613a00bd234e6595344e300bdd3bc2cb3dc96e00b325447da5cb8f2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨977,94197,0xcb394deaa1f378600c3be99983793ea500c9a03a1ba03be3200c31e8021f49be5300c7e174d099e145000c1288c6cf3b7e7d00c5cca2e9aad160300bdc6e64c94d348e00c31edbffc983fce00b9271d8f45c8eeb00bb03846367936ea00af56efe8e7a8fec⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨589,100030,0xbd74afe79a9f1cd00bd80a8d395f3df900bd8885c78c3acbd00b9c2062984fe37000bb04211f3c3f5d100bb182386517385e00b32b277b94f08a800b530fefecbf851300b590747adc05b3600c5f3da3e9e0620c00c155bedbda0021200c53843f4f55399700bf9b3912ed7dbec00c352852de21129900bd8de130dc83f2700c12d985f2f2c3d500bb24d6048a1399200bd58eb50074262a00b5cae06c8417d5800b556ad9ee89592000abfa81d3495dfef⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨314,101157,0xb9c708a2374806700b9d4382af10ae350000000000000000000b723c1229e3c17000b74d383c19d98ee0000000000000000000afce676631ecfb100b1a531f3eef124b00c3337b5053238b300bd9c94c01c7c6d100c17ca271837fedd00bbecb76fbfe2e3400bf9bce38c652fe800b9dd6739d28092c00bd76116c549720500b768d1ab24e584800b9d17349b4be8d300b3253264bf0b35600b1c10c85fd992eb00a93063edfc71b3f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨372,101311,0xb71ee445a22eb9b000000000000000000000000000000000000b38df66e8be5942000000000000000000000000000000000000ad807085fb85f1b00bf78e0459d540a400b9f58ebe450ac0600bdd2be4589599bf00b92c1e94dc135a600bbfbaa95e05f0dd00b725185b8f5bf0d00b9d1f52db91848b00b3ba9335b9f65e400b724c855137407400af4131abb5b95e700af0b73d8368c5f900a54ed54ebc3ee55⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨452,101524,0xbbd500405def60300b7350711145810300bb2196942d3829700b57099b166f048600b9391670b62fa4300b3648d92761879c00b71a03369ccff8a00b10115f3a8ffbeb00b34f039d152d21100ab385203cdae5d300ab2a2d3baae8ae700a145ffe8f35c925⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨308,102647,0xaf8aefee9c1987d00af978de2b180d9f00af9fd73a0012de500abd051e98ec506a00ad0c83753c3476200ad213a2cfa9dedb76a51cb0bb8ba3c1b00a72d27c7d048d0b00a78dd61cab2057000b925005dc0a499600b37c373f7e56bed00b764d7af47d6e0100b1be295674d3b2f00b5796be078e854800afa57c7b64e6ae800b3480c889fc36cd00ad2e5f1719b1c9500af6c8aa881f3e0100a7c90185551390e00a759c9cc605b2ed009dd7fbd777190cb⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,103566,0xabe11c4dbd1196000abef0e84041d27d0000000000000000000a92c211a841b81100a956fe021d5e6470000000000000000000a1d3332ac3df81d00a3a305396751edb00b5649a46354387300afc9a1acc0e25fb00b3af3072404c9eb00af0ae3c2caadc4500b1c77aec87ba10400abf8c4f86e745c500af93794a2488fb900a973861715bf32300abe7d161139cc2700a5246fd881291a200a3cf80eeb9c15b4009b2deece196f037⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨346,103672,0xa92ea79ec6a0872000000000000000000000000000000000000a5993530d80f2b40000000000000000000000000000000000009f878198956dbfb00b1b383d6fae3f2500ad157056595c41a00b107844a6870b9a00ab445f180de3f4f00af17e80ac7c8e6a00a93536f5d449a8200abf55c61b96a7cf00a5c73fecde1322600a9330b89ad2cff500a1425fae53f0fef00a117a689d840513009751d88d7146a60⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨417,103841,0xaf0e2acac7a39c400a95521ced93dbae00ad4631ec07270b400a78dc67e663756300ab58b899960618900a5780d1b24b83ba00a92f847168fa63700a3091ff544fb48a00a56115ba32cd9f7009d405338646d8a4009d3cb2132f9c7e2009352ba758e3e75c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨279,104882,0xa1a25aa768bf74000a1afa93cf43cc4500a1b86695cbd4137009de516e6f1c9c59009f1808f7bcc7328009f2d658074b648076972ce6bd26882ea0099397afebf457f300999ca3ac30d9e5800ab5112263c337e400a5a3a580250b83500a991e1335a7af7e00a3e21ca898aa53600a7a0563e2b9e52a00a1be5adfec02feb00a56311afba4bd89009f3af3a32cab8bf00a185d2d37fcfa360099d9534e7877d5100997900d6438be10008ff35b515b6eceb⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,105657,0x9f00d29de09d92b009f0832ba504ef6600000000000000000009b3d1eef25c3cec009b699319b78b7af000000000000000000093f5d3cc2d8b1a50095ba14a7cee280300a79ad6b79268c1d00a1fa81201ed064e00a5e72dec038177e00a121c68125be80800a3f944a2c27a517009f0d559c624526800a1b8673dc3f68c7009b87284800f1fa8009f076132ac4cbbf00973286d03aab14a00970042408305e38008d44841841c653a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨319,105610,0x9b46152c19f22bc00000000000000000000000000000000000097b4b7f8cf0ecff00000000000000000000000000000000000091a81752e1724b200a3f803a7f11358c009f34d6242a58fed00a32b88b2b5beb2a009d62ca4e112871100a138ec6cf3f698f009b4d0f0a7ddb134009f143a71afc10e60097e4c463b6aaf7a009b4f244e1ba97a50093578a392ced033009339498e26fd1ef0089705e5f32d547c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105663,0xa13aa933a6c2688009b7e961fd0f3ffb009f759393c44b5720099b6dca3cc7b3a5009d84c9bf692275d00979928b47757af0009b51edbb6f8a68700951de6604c8730500978674c86fb3564008f5d0213f35b322008f66815c3d91afc00855b3a3c138b3bd⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106308,0x93d0becfb73e78f0093de9b459de4dee0093e7db560bed723009111989330213d000913896e1df0a79900914ea21641ebf8f00894c6a1d1b80362008b6f4aabcae4dc3008bd409dabd69a97009d860bafed61e6b0097d91599413d1e6009bcb1b6ac01bddd00970c66858de3d400099d6f2ed3b987a00093edfb8ad9e798a00978f0be5f2b130e00915c7c9112596ae0093b8b884e896d1e008d09f7e5a12988d008b881f6ba84f599008301b314b29cd1f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106531,0x9114dc2ad74c3ad00911cbd7e11728d700000000000000000008d53a5692b8cf21008d831547c59ddf8000000000000000000085996c44327a0f30087c17315285e3c40099ca214d1174fef009515225ddeffe0f00990d0e05741055400933a30495d0f054009714d7459ca632400912224c0db3514a0093def6c95d979db008da22495742804400911b4dffc31b27600893c865b9d6805e00875f5d4b84870fc0079e94bb62095791⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106320,0x8d44242611e63bd000000000000000000000000000000000000899ec55142b74e700000000000000000000000000000000000081c315ed6eae345009704ccf7fef1ac100913b6a06a0ba0fa009533082c4aeacfc008f66ade73e1216c00933cd588d087f3a008d4b68d240ed78e0091121dc933dbe6c0089d1a5efd1e5c1f008d3aac1330dce1300851185be3447ed5007f6c6f328ad550a007349108e8726e03⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106679,0x9327af42f23ab95008d6512dcb6d8acf009159b64a9383e9d008b923dddad92ad5008f5e805c4bfb1b90089694b6d684ff46008d2168e2f5cb01b0085c9c84be645010008920311b0d6d271007f09095cf5c185c00773d3f90af6a6fc00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108651,0x85429e249c29edf0085535289129cb9a00855cc7d7bbb48a100810b500c5c8c8290081594c8e2edbf9000817fb174e25756b0075477d817eff46800799078acfda5167007b121e0936d6519008f438809e393de1008983b500834029c008d70bfc1aeac54f0087a7036353189e6008b63ba779ff804100856339ac1fce44f00890ad08004c45fb008197f2e20152c6c00839cb4744bb9695007b3dcbb16abafa70000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111387,0x8132a0cca2229c40081416393f9beb9400000000000000000007bee7a047453583007d41f6504160cdc00000000000000000006fed5bed701100600759cf41e32f0663008b48f2792800fca0085860cb4da432b200896cc4e6189ddcc00839cb0ced977c12008753fba1250e8c100814b2e8700fcfd40083f1932195e2669007d7003c69714f19007fa295f5226ed5b007747b372f2752e60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113322,0x7d2499042d6bf130000000000000000000000000000000000007902eae079599520000000000000000000000000000000000006bfcbc8a1af7f2400873c8916fbd22d40081748f48f51e869008558fce501bfd68007f83149855afe4200833bc3d8a0b95ac007d2fea7f50c772a007fc9c458dcc6f480079461b2a0316a15007b8f6269e33d6e90071edad312a6ae2d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114620,0x832681a6e90d92c007d58ec30b9c905800813cf1999a0e6fd007b61475bd34ed51007f1cb5195f81d9900790dc909a4336ef007b8e5f305bd19a8007501849f8af81f700773cc6ab854cdd60069301765825ff920000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 309609148199740278564234875016860326910761199867440169057946942

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
