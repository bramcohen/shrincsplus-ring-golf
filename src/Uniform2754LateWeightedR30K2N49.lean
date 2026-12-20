import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,49,30⟩
def factors := Factors.ofNum 4932 8418 5500

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d508616595281ac00d508616595281ac0000000000000000000d708616595281ac00d708616595281ac0000000000000000000d908616595281ac00d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨282,65538,0xd5caed5b26254a6000000000000000000000000000000000000d72a9c2d08f573b000000000000000000000000000000000000d75a812046bff3300d90af3f5135d4ab00d503747c529072f00d9645077c05c09300d55a719cf41852100d9daf9ecfa721f900d5cb6f11035b6d800db3b88dbf06e11100d72c3f049e9347d00db9a8c7f57e8e9000d766a12172d983600dbaf4d59dc31c1700d1726fcf195d050000000000000000000000000000000000000d7d1ef55f4e54ab000000000000000000000000000000000000d92eff570ce51a2000000000000000000000000000000000000d95ed1fd325cfca00d72b481e84368ad00d707923bd6414df00d78f6e33144e35600d75fda92aa7bb6800d90a1c0f481228f00d7d2749fe685bc400d961148f215115e00d930adbcb51398f00d9c84c7c0cfdab800d96b47a066be01500d9bf708aafb3be600d3438f990fdf063⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨461,65538,0xd948c4b44c8883300d90f84542393b5700d9650e2b7d82c7200d924712d8674ecd00d9742c81cd2406400d927d942ad8e93600d9669f132b5a98900d908a208aea3c7f00d91268659577cf700d714341215f933700d3b2c1a69689c8300cf988e06f9e87ab⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨445,69333,0xd7770aa5889e18b00d77c46ab0c6219000d77fb6c187cfbe800d5b8f0f1a2e7c9600d5de5ca7729f9a300d5f3af0ad24bd4300cfb6b36143c831600d30b350f3a87b2100d360b53e52b18f200dd2f04c148f615000d908d7c48934b1400dd166a7d702daca00d7dee576735144a00dbda0c41172957300d7820e5a9a46c9700db6389634764aa200d7009b5eadd989b00d98c3be20e4f00200d39508fe83f3a2b00d397f0882c55b6b00c9c6712f6d175b400d77733b11fbeecf00d77c6fb6a382ed500d77fdfcd1ef092c00d5b92e2b3652abe00d5de99e1060a7ca00d5f3ec4465b6b6b00cfb7c40598d99be00d30b79384fcc0cc00d360f96767f5e9d00db5b46edf68d1d800d908f1c95d66a9b00db4014a2c26a68500d7df157e47cd10f00db115033823f14100d782376631679dc00d99bbec678d799300d700b9fb778efaf00d7cbfff5571591d00d3954d279937fd500d1b7a783437b3d700c9c890e0632b4d6⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨631,76776,0xd5650f442d0bbdd00d56a64fccad53290000000000000000000d36c3b29d5cd93900d38a63376831bd30000000000000000000cd43594d06f214500cf577ff30001d1c00db800613396eebe00d743adf82431a3200db3ccf2367c737600d70550b0c80511300d9dc8132e5969bc00d56e12aa418b0b100d9372e12af0f3cb00d39e35a06b31df300d723af3bf91fbbc00cfea56d7e6c816c00cf353e76100a4fc00c70d3bafd1eeece0000000000000000000d5653f1325923c900d56a954541b9e5d0000000000000000000d36c344b3a942aa00d38a5ecd1467d4c0000000000000000000cd4083fedb53b5e00cf562a4a876bd8100d9bb2fe86cdbbd500d743ebb2e0548e300d96f15d19ba77a100d7057e951209d3100d914ebd41aaf55c00d56e43457e4581000d76b63f96c9343d00d39e32c4c6582f100d555ddaf7dc7e6f00cfe90e08bd3212900cd5e3b6876da0bb00c5d93a567910f6e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨549,82032,0xd31f0a44552203d000000000000000000000000000000000000d10bdeff08a6202000000000000000000000000000000000000cb0d99fc3caef4a00d973bfe423ac6f500d531a8eec53d1a200d91df24441fda6f00d3ca37ee93ab19900d78b43cc6bd8a2400d322e9954ae866e00d5d177f9b88cb4a00d11ff6172fd11cb00d376cd401189e3b00cbf93a591175daf00cb717726ff282f700c3064a6aa961994000000000000000000000000000000000000d31edcd31c103e7000000000000000000000000000000000000d10b048991ba52a000000000000000000000000000000000000cb055aaaaaa655b00d7aefe49ebdcc5100d531d985c3e26b000d74d0efcc3d2f1200d3ca54b4b75857400d5cdffeeb6e198f00d322bc9c9cd272c00d51197594d517b800d11f1c568671b2d00d1bb39abb0a82f500cbf0ce5a8cb34f800c9a61672cbd7d8200c1d0c6555e836ba⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨535,86171,0xd55f788334545bf00d1e72201d608df100d501ac104eb5bf700d1582b371ff226700d34dbde3da8cf8300cf90deabfac183c00d1687c23cbd313c00cd59e483190736b00cdf59bfd318935000c7a02f956a1a7f300c5cb482113e21ca00bd96f4f64fd5453⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨420,89911,0xcbcd8f873fc3f1c00cbdbbef0abddcca00cbe50ff2914a40b00c92615fc624015a00c956ff4bb75d4a200c972ddc46ef462b60c1430f18861a7c900c3812a72cf1f8b500c500ffe27680f3e00d3ad0d932472cca00cf543f23e86144700d32a02391b50a5400cdc7e392d13c98300d1678a0dc8994a700cbeb68d64c56a7600cf5f13f1fa97aab00c9848d0c10f69dc00cb9cb0320500d5800c5286c4e576544100c35b5df3175462b00bb1520cddb628a600cbd19901f943f7f00cbdfc86b655dd2d00cbe9196d4aca46e00c929d0f640fdc4700c95aba45961af8f00c97698be4db211760c15873ab8a45a7d00c388674be60b12f00c5049e4f01f6b7b00d3741fe6061f8e400cf56bb848e5c89f00d304118605fe10900cdcb48e2181501800d13b69c171f84f900cbef725105d6ad900cf3736ee6473b3700c9884805efb44c800cb76c608c5d33b400c52c0abae2db07d00c3380691b0be99900bb1f6cca5056aac⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨487,92710,0xc913428117dd24900c91b4d6413059f10000000000000000000c56a9d804d94ff700c5a2d1de9566cf90000000000000000000bf040f000f325a700c1034ce5082571b00d110a17341fbd3900cbab082395c79f000cf6f5782002d08100cb15288f21f0c0800cdade099d7ecc7000c920e68140389c300cb9f4584f39741300c5c84719aac94ff00c9087a62140950e00c17048a50ab170900bfc74f4ba676d8400b75d15f5b362f2f0000000000000000000c9182ced08d80cc00c92043c31ad7e2e0000000000000000000c5732a31eebb56100c5abab1fcceb3740000000000000000000bf150a39229c70600c10c808a7518a7a00cfd9f0b15824b6400cbb18b862c811a500cf414e1a2c8ba2300cb1988e6964123f00cd79b77989d1dc200c925e5046b1d4d100cb6fd70e9e7b3de00c5d150f0144f54400c7dade31933dd4100c17a2aee1c39fe600bf9a1bea9222a1700b763c230d3f5a9b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨581,93928,0xc54d362b1f75183000000000000000000000000000000000000c1dbb33c8b9c525000000000000000000000000000000000000bbb2c2af65d84bc00cd48bd78908531c00c9001194f61632700cbb5f3dd98b3a3300c748ed0e585f32400c9fc9487156c2c900c554be3ce22715a00c7ec302b47449f000c30b3ff19abb94f00c53e9e3ee578e1b00bd83bed6eca882100bd0ef5a83eef77900b3749dbcea580ba000000000000000000000000000000000000c55e9e74889de75000000000000000000000000000000000000c1fb67d3f3fc378000000000000000000000000000000000000bbf65d0600c7a1100cff62deefc4477500c90ba2bb2cbf09300cf4e816b5909f5100c7584078665ba2a00cd847351cd14c7700c5663f1904d344100cb77ee2a8e4721800c31b6d655b43d3a00c7e6b79bf469f8200bda7f323b4824f300bf9dea2352a3aea00b3ac27539667a85⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1292,94412,0xcd2940a0c77c16100c5467a4a017bd0900cb89d7203a6fe9500c3a2b1672438efc00c9c5a08d311e78300c1b15ac804f6c5a00c7af10602e9c95600bf4cd907237bce600c508913fae65bd800b9b689b779315c200bbb7748696aad5000afe9d0ada4ffa99⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨717,108684,0xbf797ef4a42f08400bf86e1a586e2d2100bf8fac32fec420400bb9ce4c35648b6800bbe1224203ad36b00bd0402119fe662860b3ec95521bf655900b5f81379341750000b74dc498689c29100c94627b37fe6a6600c3a0e12672d121c00c7774a0af9590d600c1cd0f16d0fe01700c57475a75598f6300bf95a97c519f40600c32fb2eb14f04cf00bd105841a6a60ae00bf3be56774114a500b77fc98f17a6f5600b71108c1ca92c7d00ad5eb071d47e7ea⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨277,107096,0xbbb0630b3dcf5f400bbbe390e8d025370000000000000000000b7fca666286d2a100b925a2f910d93460000000000000000000b164412813e4d2200b34c3362304589500c56319e5440028300bfc0f264fd8d94200c39ebd6d0a4243d00bdf8d1f8111c26800c1a4c4c9747040b00bbc7df983592aa300bf653c9d0e3503400b93fd532df7480300bb9a5f781f24ed500b3d7ed151db452300b349ae851188f3600a9882ac568e8c4b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨320,105968,0xb9029cf67e4864b000000000000000000000000000000000000b54c625a55c696d000000000000000000000000000000000000af17d189d5d3c5c00c18f929587cf7b800bbf811b65e3933600bfd86189f1b6f9d00bb1f63f7a87c03300bde79772de10c4900b908c471daf867300bba67753fd51f1700b5758bd7a45f1bd00b7eda887e86de7e00afe73c0d8f98bd200af75f58ac7cf6ec00a596f645dd8fbe4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨415,105541,0xbdd0f46a04d22db00b92385e059a68ae00bd13a9ee570d51e00b74d415432edfa000bb1c664e8d8eab800b531a99474c831c00b7e5162d85c63d700b19ac580a33e05700b50b1048f9df9c300abb539eaf4d7bfc00ab7ace88596cda500a16e31b0d8ddc26⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨309,106427,0xb13fb92d8507eb000b14a8a1f39d4dd300b151a4af702c89b00ad5b032f9d6a12d00ad95191c3f975ce00adb631ca55de6bd60a5575f9d249e3cf00a79027499a689dd00a90bbffe3a6b1a300bb11fe30e9f789300b552fee63099b6300b9411ecbe79e83300b37df875e08022800b7447c4bde9a2f000b1567ba90ad9c8e00b50aa6ff8fe7b4800adcb323fd23888d00b10fc73f1267d7b00a9352aa398a6c9900a797c8c0f61e224009de5705b95ed5cf⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨276,107306,0xad714ad6d92d8ed00ad7ccfeaa7e8bc60000000000000000000a9a7f4f9c63e4c200a9ea864acc57be80000000000000000000a30f6d69cfb102100a5086f7978996a900b73be3dc4c68bf300b1829b47a9aa2a800b56fc4a95b4321100afb133be07678c700b3734856e94794700ad84d779ce65e7f00b1372ceb565941400ab0b7287f51b59c00ad5b47c3ad5dc0400a57a817eded43af00a50190775efb762009b26bfc188d73d3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨294,107409,0xa9b90259961150a000000000000000000000000000000000000a71394c117d332a0000000000000000000000000000000000009fb651606b5ccc300b36d679a43cde3800adbc110cd83a4be00b1a9c7db9b91aeb00abf2ce39e15ac6e00afb04ff54541f8400a9c3674c53407cb00ad6e9d261a439e600a73642dd1be3d1800a99ff0bce5d0e3c00a185f9d6c5017ce00a132dfc1dccad6a00973e3cc2ac3e91a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨390,107542,0xafac158a0fa566000ab02281bbe8129e00adf1dc8c7a6eb9700a9214d3c4b8970e00abf701109e2d4f100a7038f0381ad12000a9a2f121f8bc2a700a353a2da1c9992000a5c09c4c34948fa009d5b39a3f37b7ce009d39b5e00ccef7400932334274878989⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨288,108640,0xa30e5e3b3755c5e00a3178d8778cb2a600a31d95cb5c56812009f1de4f320cbfb8009f4debc66125694009f694932d661004609719107568b1d04009941f220c0c953f0099ad6e8baaf9a8000abf7d138d6f079900a72bbb35cc1d23a00ab2120b4221fa2b00a54a9c5524bf47800a91dc7b7e02c7b600a321b1e4542f3a300a5ca952f5982761009f7aa696d844a5600a1c694b17fd165f0099ef36d27a51d9a0099554dab5048d3a008f871afb3bdb5d4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨254,109564,0x9f376a5ec764645009f412bf021e151300000000000000000009b5d4bb92bc4768009b9440e38f2a2a8000000000000000000093c056b9b8a3a9c0095ad93616eb743f00a9214911bba5ff700a3549dda05e250000a749cc71dd6e8b100a175a359bcab28500a545ca4e2b04ea1009f47f8e46b8cfad00a30af67b60893f2009bb8e343c7b48b2009f231fcad43e435009731c508c4226f10095b223bf0860936008be030e65220cb1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨273,109612,0x9b739cf4d3285e300000000000000000000000000000000000097c76f726b10e47000000000000000000000000000000000000916ba625880439600a54d426652ec603009f85ed676fef3aa00a37c84c8f3bf49e009dad2283094370900a17a7fd7c4ed4ba009b7c651d26bd8ea009f3a845142fe5da00990054bae79d9a1009b5e4b9f2605a8e00933ed4bfe58c0470093043e3a75d48ff008905c97b232d7b1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,109641,0xa1855755fb176b2009bc483e5295e3ef009fbc35a225828bd0099f1812471a99bb009db869cadeb5dcd0097b6267f9b7a7be009b685dec34d6ed800951a21e82c2c4de00977cb2d855374d6008f2104107f8e130008f0c8279ee303680083c2746b800764f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110319,0x93cf399a3d0140e0093de117e2bd843d0093e7f95941446e2008fefc23da72fd3900911e5be2b01da8a0091341cba00646730087ea0dcf320796e008b210865b503f59008b74763e2f2774c009dc43d14f168498009906265f276e7a7009bff59ad124d46500971ce5dbbe3a2920099f301d573aa6320093ee88abfa0885f00978c4d19b7767f1009141c878f0ebd48009389970032afb59008ba9605bbb55807008b0ee03ff009bee00814515434030927⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110615,0x910d38aef0400540091154656f661a1e00000000000000000008d3370479074b19008d60906e0e24aae00000000000000000008586d43b656a296008789c3f5fd14ac0009b0007811c837780095287d09c0452060099215829f1c1894009342931592fa0f600971c47b01d0a63f00911ace4fb6ee7550093d0ef984adf0a9008d7e27a82130c63008fff817e548842400890f8896f4f16cd008767dbb10e517f4007d9ee2a6a3932d0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110015,0x8d3a6823457d1e200000000000000000000000000000000000089824772d18cf5e000000000000000000000000000000000000830823f2a12ce8e00971dbf7381816f100914b217d71822d7009544c59dde4015e008f6ae9677bf5d39009342497ffb25836008d41a1acfbc7d9900910b8decce06c610089b1ed509c5bfe5008d29e2aaeb53d7200850906374fa73990083214f42da283a900753658e50673cc8⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,109760,0x9339cb017a01931008d6b8bfa34e00f1009164c6cb3e2702d008b8e30b65fba49e008f600aaf048a92600895c468cdfd289c008d1d0a031b06db60085b58c58e20e74400892003381239651007f436389cdcf3170079df71c92b10f07006d5e084c66cf96a⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110928,0x853dca6cf62ff8f00854de4b87c1da4500855702c7071ec9b00811544e44e3e38c00815fcef590ba48b008184816b370f3c300759c445678184990079ebcf78baf0161007b500d9a0cd4aa7008f531dfbd38eff30089871d805f0709f008d7b3c6ab58961f0087a33f01ff383dc008b68f59f39e7ad300855d39280a9d6fa00890fad0648d5dd900819bb062c2cd7fa0083c6ee7cc520cec007b8559168f26ea500715f63ecd2b9ded00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112822,0x813b06e270837470081496eebe5ceeaa00000000000000000007d13757b3af7f18007d5cb351ad17c8f000000000000000000071368974f49c58f0075fb23b9feff818008b5c50fb5a114fa00858ed87e6488df600897e6b919c623250083a2eac8d819e330087642dd2d35343e008152fe7c4f085ac0085099a294b63d51007d89de1d2c5ed71007fe1e47d5f671c3007791be69f41b29a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114048,0x7d3b53d34595803000000000000000000000000000000000000792d0218f2f6d5a0000000000000000000000000000000000006d40374b3e4e18f008759253c554040e0081896383d44ecc5008576f9e5d846e1f007f98c409d5efcd0008359b7fbd25241c007d46a77d0be1b68008100bc82e1292610079709d2707fe32a007bda3fc3afd9a1500732f2308857301d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114961,0x834e8aa0918b33a007d7bff30534e113008167fcad4b5c6b6007b8667f97716c62007f466996af6d96900792ff0e6360dda0007bd2b9d44fbc15c00753196c301d130d00777f84a12209e4700697ecf94f9c6e930000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 44814180777765574329439672510047060991479131583696848427572708

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
