import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,44,30⟩
def factors := Factors.ofNum 5022 8796 5623

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d514408c1531c0700d514408c1531c070000000000000000000d714408c1531c0700d714408c1531c070000000000000000000d914408c1531c0700d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨337,65538,0xd5c7ea727d6a627000000000000000000000000000000000000d728858be264639000000000000000000000000000000000000d75762486d9664000d9093a939f59e4200d501c9a0a13f24200d962029be8b68fe00d55836a1b3b74bd00d9d7de143057fb400d5c86c285aa085a00db3961edebffb3200d72a2863780237a00db97591e9cb5aa900d763824999aff4300dba9abfca7e9ff200d1461be72559593000000000000000000000000000000000000d7e4440c22ac467000000000000000000000000000000000000d93ac9efcf5ff34000000000000000000000000000000000000d96bcb28a2a7cb600d736b3602886e9100d711fa3526f39ce00d79eaadd266e25200d76dbd74e9fbbb500d9143cfb975c21100d7e4cf524891c7700d96e6a04ff0a66600d93c8ba90a25ca600d9d90a08d0d4eea00d978d005e4e1be100d9ccefb190c87e300d32894e6b8488ae⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨539,65538,0xd953691d66a406700d91873100d8061e00d970562d543c7ab00d92dcaffa274c5900d97f6055565e87100d930beddd1fcc1f00d9704317a821b4900d90f62e0c81616700d91711c7c9e247e00d714f95a842645300d388d2fda6a013e00cf5eee9ecf3d03f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨448,69465,0xd77bea155fdb95200d7814e671cec5eb00d784d8f4fef104200d5b86ff0dd9578200d5ded01ed1ac7e000d5f4adcdc878e5300cf8b65899f1887f00d300d21e6c9bb1800d3568f5f85cf11200dd35d02617899cb00d90e9cfcae1be2100dd1bf1506a043e400d7e7ebeb47be5b400dbe177b9677ccab00d78742961a6778600db667076079754400d70146f24eff01b00d988c1388a29b3600d38b087fdb0f2d300d3618a2e2c93e8f00c98a34b3f2c8f1300d77c4f830948b4a00d781b3d4c6597e200d7853e62a85e23900d5b9065e7122ac300d5df668c6539b2200d5f5443b5c0619400cf8df7f75bf259300d30176b9dbd225d00d35733faf50585800db730e695f86c2700d90edd6769118a400db55290212a27c200d7e862d4cffd51700db22244a347c82500d787a803c3d497d00d9b1f55b2eb76e000d701922918c59bb00d7dcee0a34e10dc00d38bad1b4a45a1800d18f01051c09fc400c98ecd80dfac2b9⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨608,77028,0xd5628d0feda4dd300d567f8e4b53b0a70000000000000000000d363c75334ac5fb00d3823bbf2281adc0000000000000000000cd1fe40b153626600cf42d967f409a2800db82aae8a02d77900d745863f728152e00db3db55299d840000d7059d713a9dd1400d9db0072dad883700d56bb5f8c9aaa6b00d933590766a023900d3964318e98006100d71b494e1745f3f00cfd3fff86501ee300cf0d4b2658010d500c5cca0b189c6b8c0000000000000000000d5633eda7ec49b800d568abdb8077c8c0000000000000000000d36474455d7c47800d382eeb8f5b65d00000000000000000000cd1fe2fe826f14500cf430b95541fa9600d9d26224eca20f600d746267aec71f7a00d980c787243e0bc00d7061efec75165000d9208fc3782b88600d56c69bc1fd25b800d7773f5b3240d7400d396f9e64abe7a400d55b43b88da2fac00cfd4512d6e5abee00cd3f2751257b6a500c59b1859958d17a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨547,82348,0xd3178b03c01b213000000000000000000000000000000000000d100a45a5121ace000000000000000000000000000000000000c9da56fbe97509e00d96fb73ab322ad900d52de43449c094b00d91985d9963cd0900d3c235b7c94a4b600d7828ef144901a800d31b69a9dc1711600d5c2c6636fb5c6800d1149fd218aeb8900d364725321f33be00cbd2286d987490b00cb3c7216d96636d00c1b4c3f040ba1ee000000000000000000000000000000000000d3181fa5836d7cd000000000000000000000000000000000000d100cdb2fb96a1d000000000000000000000000000000000000c9d1866fbe57f3100d7bd95cdeee593200d52eb25eb14694f00d756c1c850b5bdd00d3c3555000d812d00d5d852a4f58fa4500d31bffedcac67fd00d51504c8d9fed3e00d114cfbb15c1b8000d1b8e5cc0079f7000cbcdf942d8c9b2700c982a03409feaf200c189ec5e91611b2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨574,86521,0xd564be26d0e290200d1d9d2c7dc406a300d50439e899be72600d14cf9d019017b900d34e8c310522b7000cf805bb28b00df300d1653414aff66c800cd462bf67e0eaed00cde52c98ee2d81500c76ecc5199ed82300c58e780838c69b500bd46fddba35b28a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨457,90324,0xcbb0423fbdd6ca000cbbddc15b7dbf0600cbc6cadae35c13800c90ba048890508e00c939bfb26e60b2a00c9540766744c13a56c10c56a23b07dd500c34c8108eac174f00c3be0c8b1dcedac00d39a5ff5dd3ed2200cf44d5e1659392d00d31b75a2432441700cdb078a7107481a00d1530fd13c8434c00cbcce0d0f5c356a00cf465ec5c72636600c964b48f36aa2fa00cb728a9f337d01600c501c50ce06c15c00c3199fa16cbcd7800b9af973235908f200cbb4058bcf872fe00cbc19f61c98c56400cbca8e26f50c79600c90f0d7bb971cfe00c93d2ce59ecd79900c9577499a4b8da956c11f222ad8ea7a000c352d0a89f5d1dc00c3c45c2ad26a83900d36ecc0b53a449e00cf472d198feadd800d1fdeb9aeebeec700cdb3a86935da8d100d1329f5712ea2c600cbd0a41d0773bc700cf2a5e4098d27f600c96821c26716f6900cb5bca1ee428caf00c504ecdcbab9ea300c3051881370f6b400b9c028be28ddf89⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨521,93228,0xc7f6b6903bfab1400c902f2e780eb0400000000000000000000c5406f52742927100c574a86abd1d20e0000000000000000000bda47a53627ab8100bfb5c87cc4fc5f500cffee5c24a0d75d00cb8f33c482c4d3600cf55dcb9e9d6a5b00cb01111001d4d7c00cd8be11afeaa4db00c9083c3cb68ff2f00cb782c20448fdd200c5977cb0aa3206800c7d053807ec510700c13a4960eb4309e00bf65ef40faa0ff300b707da0fdc0023f0000000000000000000c7ffb505d5ca4e300c9077d45a788d2c0000000000000000000c5482545cc122eb00c57ca4b16bb08dc0000000000000000000bdc46c181d28cad00bfc5eb921d8ddf200cfc9ab5acdbe8ea00cb953bda62d52bb00cf3439623aaf47500cb051a1db2c692600cd669e2393dd72800c90cce31784d85900cb57ab8fbf3f7b600c59fa5979ead0bc00c7ae8564e8b84d500c142f33337dcb7a00bf4c875dc12fd4300b7102d824286d48⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨599,94549,0xc52899b013351f3000000000000000000000000000000000000c19acc94de50cfd000000000000000000000000000000000000bb5a00480a5bba200cd2ce779c65b60c00c7d37e4e5c5f21b00cb8dbc1405ae1f800c7298f429ca261400c9c8846d0a07c3f00c52f938fd0fde0b00c7b25e0699aec1400c1d0981b8dc574f00c5114b060b1b44200bd412ed4e3a18c500bb9f1c08583ab1900b313bae973a37b1000000000000000000000000000000000000c537c0e8fc1aa06000000000000000000000000000000000000c1b601823e8ae97000000000000000000000000000000000000bb93a7aed4efc3f00cfd98ac7c4090dc00c7e7eb621d632b900cf38f6ae013832e00c73706362b234c800cd6737b38c947c400c53ed15898bb8d300cb55c9dc518d72200c1ec63f2471a7a300c7ae16f122ba88e00bd5f9bbbf3a5a3300bf46a29ed0ecaf200b3412eb2c281020⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1354,95089,0xcd11517143c883400c521c79abb2221500cb671d7c4dd413600c37023ea7badf7f00c998a2add8b905700c17712030c9a66e00c77d94f9f99ab9f00bf18778bb053dfa00c3c673eacb0344500b95a4cf75ff1bcd00bb51a59f240006000af5e3d0afe25d69⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨760,110793,0xbf4bc1458b8f76f00bf57fc6e5acf75b00bf6004e31384e3b00bb5a2f77ce41f4d00bb95cde622f018500bbb7c63952e1d2956b37276145ac053b00b58aa62c4d97c8400b7070ac20d2dd5c00c933a4ecde9537200c3832ef420ead2800c75ac7e8da0e25d00c1a2d4525a36a8400c54f6fe2eec1b4f00bf657defca1e0eb00c308d1e3ee02a7a00bbcd549992ed09200bf05c292f2b74ac00b72f42fc278dff300b59193ba29c368500abdeb81d96c5167⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨286,108937,0xbb6f56e40cfe9e800bb7bad604e96fc80000000000000000000b79c5763a675ef800b7dfdd904af9ab10000000000000000000b1039ecd6c5be9000b1fb698f8fa050b00c54260412fef27200bf9152929058cc900c3719ac3a62aae200bdba45fded44da600c16e3e08e062db300bb8449ab78114af00bf2dd7ce077feeb00b906730c595281200bb4ba6068ddefaa00b36d0d154011c2500b1ceac8e42a909800a904e5685c07106⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨316,107678,0xb7a9f180feb3241000000000000000000000000000000000000b5068129443932a000000000000000000000000000000000000ad90dadd44bc54f00c15e04b4c690ee700bbb2e62e5b1dcf100bf96a4360939d0800b9e69e1f7ef2be100bd9a958671946a400b7b4a1c2efb966600bb5a1f8ec69933200b5293b87bbf3f3a00b784d4205acde1900af6cafd3f5dc27600af024a853dce1a100a506cd1382a9dcc⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨393,107150,0xbd89a99360256f600b7e671bfddaa7d000bbcb2b3e8f36a5d00b7112108cb88e2d00b9cff8ef12aaf1700b3e89d14508bcf600b7816176967444900b13c542c62b8c8000b3978ce97c8f51100ab34640974aa46400a9fe8b37e879e01009fc8c5966cffae1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨316,107978,0xafedbeedb5a24d100afff0932481dca800b105321f0b9abdd00ad004bf8038326900ad2d07118dac64c00ad4683bfbdbee5556a3c25af5ad93dd000a713b8927834d0600a7732f7efb4e4b200b9c0c81f321373d00b511cb417fa344e00b902d35e70a148100b32f2bdabe6e1a700b700277753cb6e800b109106594a99c800b3994f848e6d59400ad56b013c4aaf7300af8cc193e42b49a00a7ad9c5221ddd9500a704ff76eb46af8009d25a574fed272a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,108870,0xad1423d9c64a54e00ad1d259e92e16460000000000000000000a92eb718d271de000a96119fbec452bd0000000000000000000a15c7466c599d4200a3642e6f22a786a00b5f5508aad5c4d300b12e7c7b011e2ed00b51f30589a2c74400af4d0d99ead86c700b31bed911a761b700ad236d96a10344f00afcee6eb05464f900a982b6d2649360200abee560ffe1b49500a501ef1029662bb00a340e960920183500995eda14660fd00⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨296,108985,0xa94002c931aa4cc000000000000000000000000000000000000a57fcc9ec7f976d0000000000000000000000000000000000009f15def2c1f2f2c00b318e993030358400ad50969368ba16700b1422015d3060b900ab73879a5de7e0c00af4064b86d6501000a947f07a5a5468700ad08a2e42ac533000a5b35fc9e387a2a00a920e551b7d264600a10201206c021f4009f76f5102cbc3bf00956d26e97499b70⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨351,109092,0xaf3f1f1d059d0da00a97b85e602ccad200ad6d645b1db007600a7a22a9fcf3445c00ab69eaa5acd5ed600a56e485b266e12400a925e280432caef00a1ce6f1d7ffc12200a52ed8e219cb1d1009bb365fe03000db009b7e070216869600091486cca253ef6d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨274,110137,0xa172090b2ba0d6a00a17eff22d82827300a187825d45a4233009d77e0f5d601a73009db9451187cbc21009dde875a8e9f15c56954fe4ea7b9bf5200978ea607da1892f00990ab6f0983467e00ab6c349597e62c300a5abd56887a1d4e00a99bcbbebd7fa4d00a3d03bc24f3d4ba00a78f295936dd7cb00a18d4f0ed567c1b00a537f5fd1ca80b2009df62c01edf874d00a127643098a74b1009933f542dd4ac7000978ff498516caba008db9183f0950138⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨237,111030,0x9d9e9a9fbd2f8d5009dac1b0a8dfd48c000000000000000000099bed2dcb6babbe009b044a1637b7d09000000000000000000093093d22d8078d4009506a72e60748de00a7962ef7a67ca9600a1d868787bf5f1a00a5c85ebb5fefedd009ffe01b3578cb6700a3ba5c5a8f3d911009db58571c7e56db00a16197e48c3c614009b1ce389f9d2688009d730e8275d8cac009578432cc099d300093f670e65b09d30008b0e84adb48dd3c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨255,111026,0x99e27a1a6a85ca6000000000000000000000000000000000000971dca83505363a0000000000000000000000000000000000008fabf837fb902eb00a3c6964d215f365009f06d9fe27e29e800a1ffd9354f2a6f1009d1ce9243be1a04009ff41f6276eb10e0099ee5f5785ee6ca009d9660704d527c5009743a20953ee2650099b6ac0d113eabb009181b2dc723ed8a009129ff9e32bbac700871df61ec1374eb⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,110957,0xa1024719b091406009b28efc64fb3cde009f22e603c49bbdc009941edc43a010c3009d1bc5ab660a27e0097160dcd47021690099c7261df499ead00935c583daa7a2440095d3508a677b7c5008d5138fb4e2c4f9008d2d58381973b250081e941af05fadb3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111549,0x9314f0ec336fd8e00931e5c5d7048e75009324a5a3efcc777008f17ea9a136695e008f476d317e71019008f6248f527cca2e00856000889688f6f00891a4b6b0c6b8a700897ba3ab0bcbed3009d1e2ef36e91769009747c2e6be6ad19009b3f0d05d93d07f00955eaed03460f2e0099315c6ba8005fa009328cf5a5a40ad50095d7d0b06262728008f732a0a8c8c0f60091ba60bdd62f3510089b96138e04747b008762103e568d65a00798734e56f3c1a1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112158,0x8f22dde4400bd7b008f2cb51da87a67f00000000000000000008b2b6a54f4e86b0008b612351783f1810000000000000000000811f6aed12e94e700851f99bea62a45400992baff45e59f4e0093560000a85435e00974c7756854306700916c6172c973b4100953dade632a1e1f008f3379bf2d436050091f1d0b7d758fbd008b846ba699cce5d008df23c1cd2a62dc0085c3dabe621964f007f31311da834bb800717cd197a436e23⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112281,0x8b3608063255617000000000000000000000000000000000000874f1615a228e1e0000000000000000000000000000000000007d1d6ea8c60908300953780d414d4944008f634ca457c9e4000935941f2058ab9b008d7a4f4d64f612d009149a91d251b876008b3e4b96ee55564008f01511f2cd46490087849eb70fd921a0089f6707e7f34a9800814f1b50b62ddfb0075800cc511fce2d00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112826,0x91412697d52fee8008b6d8c751512281008f61392e75b32e900898144c7309e77b008d4b3cb499f3c2700873ac3564794ef50089ed0d2a3467a2c0083558bd594b5e5700859cd77e699cb1d00794bb96842500b40000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114936,0x81f67d88bcc09bb008309cc65bbade2f00831209dc82fb28c007d4eabdcc875105007dc30a71aca47d3007dfc54e7ea85e1d006f99e46fb4bc9810073f53c9b5ef79120075571701ccdfd62008d3fab5a74a02dc008768fc86cee66ac008b568e8c4d55f620085700c9a8cce5ee008930aff0581acbc008317a73513e92b80085968d74b7e7571007f10433c284b4e2007fd98f6b6daeaed00758dc228572e2870000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117997,0x7daaee31ccd8b13007dc317e0b811b4f000000000000000000077fcd593ad978150079688caa3b5255e00000000000000000006b34bf8f4ae82d00071026e09c40b81b0089279feb812570200834a0c9f01676a0008733822e8c8c78d00814538a0fe3ed3e008506ab7745951f5007dd3187b6b205ca008151367be0dede90079a9e0544ef33f0007ba55967693b54000719a27f3d90a3c10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120568,0x796829a58314dfc00000000000000000000000000000000000073cc9bfd83a25db000000000000000000000000000000000000673e5f1fed3e37b008500e19e06df681007f1c16efabdc06800830524315d15317007d10e6a0b5943b2007fb1a2ee0b38bea0079795b342fe8f0f007d0fb1e8a8086380075409fbc131a971007768633b587b6e5006d34f26a70e49cf0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122615,0x7faa2b2b6eab8250079d3cb20892bf2f007da933975d42c900077b7d76c2ef08e3007b57af92413a634007524446b5004e4000779d7318e61b45e006fa7374debd6cd50073098a1563f30a800637c9b1d4f43c990000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 272487275348766748380766044414664867163974132649890647519029429

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
