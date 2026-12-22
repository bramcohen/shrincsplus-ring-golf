import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N70

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,70,29⟩
def factors := Factors.ofNum 4257 5089 4409

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d33fa7f03529ad8000000000000000000000000000000000000d53fa7f03529ad8000000000000000000000000000000000000d73fa7f03529ad800cf8f91ec427418d00cf3fa7f03529ad800d18f91ec427418d00d13fa7f03529ad800d38f91ec427418d00d33fa7f03529ad800d58f91ec427418d00d53fa7f03529ad800d78f91ec427418d00d73fa7f03529ad800d98f91ec427418d00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨43,65538,0xd572eea51261e6800d544f4112ad290d00d5ef14fcc1f64f700d5b1d490dadc20700d749f9017524f7300d71fb8a5f305be100d7b673f56a0376700d7788f445a0fc4500d91cc4da5b831e800d7c4618d90d564900d91f61623593ea800d32e78ca0c105f1⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨36,65538,0xd77bd86447d50a200d77e63ff0f361fd00d7800ff39b968f400d74321bf9594d6300d750719cbb3ce9e00d758075dd729b0200d32eb6fd3de5dbf00d5185d5fde3c3a900d55e623544c4dbd00db7d7db715666fb00d75eafb79b96c7700db9ea792e4ee2f300d77ab6cbaf1cd7200dbb12491df7659300d7813383c01a7a400dba33f6310d20b200d75cd788c3a841a00db481abbf9dd51500d5893c5afcf6be200d74542661f3997100cf0d4511e2f028b00d776d6d5cdcebc600d7796270952fd2100d77b0e65219041800d73e4b41c9e967900d74b9b1eef917b500d75330e00b7e41900d31f6f0473f092f00d510b963794196100d556be38dfca37400d905a999009a99500d75a545dcb66c4100d91cca7a013feef00d775f201e4edf7700d929f3ab96427c300d77c31f546142c800d921195888ad85600d758010af7fcd3100d7c3fa9d26f676900d581985e97fc19b00d3a845263ed2e9a00cdf7041b95816ce⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨43,68973,0xd70be941bae612d00d70e59922923ba20000000000000000000d55abb5f5f64a8200d56c1ff1be7a86e0000000000000000000d133771e47c41e300d1db52a9091f1ff00db9d807cdbd8d9b00d76a5904f5d963800db7f581fed0725e00d74aee3d994771300db4b6c815dc89ff00d71005a3e296aaa00d9ff53607b5f09200d57767d5583402600d92cfc90895300700d32f9660ce0e0c600d38581623b8c1af00cb9451a45b1e63c0000000000000000000d7030d8e584d59000d705767613f32660000000000000000000d54a462b9398a3600d55b7918c5448120000000000000000000cffa98c3de9236200d1a2cd729a1be9e00d91e608ff99b77400d760c109ee33a7500d90a44f1fdd495300d741923df07c3d900d7cdb2596180c0400d7071d7b984e73000d7658f931f498ea00d566a17b953375d00d5a583bdbb4e04400d3129b6950b9b0400d109c37912564b200c9f6acc058d62d2⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨41,76319,0xd5189d257e8ec8f000000000000000000000000000000000000d3400eeac943ebf000000000000000000000000000000000000cf3ceed60b88f0100db1bc519aba7ed800d5e0796ad72756b00d9dab050706086a00d589d058788191f00d96c7dae7aa0db600d51b356ca25389900d7ec292795c0b9500d34f1f1e777ff5f00d5eec6ccdfd7fee00cfb89b9b19eb31b00d1263bf9a255b5200c909d6686b20743000000000000000000000000000000000000d50420f90197296000000000000000000000000000000000000d31d5269f47bca2000000000000000000000000000000000000cdca99ba02e09e500d78bad09b502f3f00d5c845b4a50e0a100d74c32f3333d83900d57314ea99e3dcb00d5ffb388c50f4f100d506a5ea536995400d55b0155afe394300d32be59fe7cd0b300d35da58eb66951d00cf5a8ac030415b500cd94d38ee48aecf00c730a878b8a7314⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨161,81715,0xd59918171bf778600d3b929cd2d42f7500d5421285db5980e00d34c34483e38d5200d3cc10f4d34588900d1a8829cee767f800d31e383c3d02c5400cfa7cd8ac97118d00d1025772e1988cd00cb839fa3efa01ed00cb06feaab62e66d00c351c787ea7c43f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨378,85827,0xcf208f4919042c400cf281211908ea0c00cf2d00e5c51b8a700cbbad00492e590e00cbf6bdadcfe7e4c00cd0c7192f63261c00c53db43a3aa3b2a00c77beeb13cc254c00c7f3ec8c9de364c00d5c093784ee773700d16a4b6a770818500d5486dd3970e5ba00d1016ca08b811d000d3aa9454e7de04300cf305d41224232100d1d0aa45123481e00cd174715e43def800cf538e50b7ef48a00c91eae1112f0c4a00c7c587956672d7200bf70d2a3c6baa6b00cf2143e21f11b0100cf28c6aa969c24b00cf2db57ecb290e700cbbc4a011daa92500cbf837aa5aace6400cd0d2e913b94e2800c541a2f056dc50800c77de60c4adea3a00c7f5e3e7abffb3b00d51c9f43bd88bf700d16b0f6d2b34a0f00d3a2f91a085662800d101f99ff40710b00d311399c926672c00cf3111da284fb6100d12be0bf275ef0200cd18041429a070400cdbbd7026fa563200c91fa9be99feec100c717a7954574cae00bf754498cacf843⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨436,88620,0xcb8f7309f872b2c00cb98fcd3c18ca870000000000000000000c9394c7507faaaa00c95f098a85368a00000000000000000000c3170cf9f2d9e6d00c50bdf3bc59fb9500d34b6af09bfd31f00cf084b2980feb6900d1d643283069a1700cd6ba4fe5f97b2700d12802931456ae600cb9f9c9a49974b000cf3cf016a38040500c978153e5b43b5300cbdc3f5b885692d00c5735fcc7e1c82e00c514dc908cbf2a700bbddc8a127926db0000000000000000000cb911ed0b31612500cb9aacc79ed00670000000000000000000c93a8d3fdd6493c00c960597c2f1277f0000000000000000000c317679ef1a767700c50c5a13a8bf8a500d1a584917d73a6100cf0968ffab0344200d12ca645867123600cd6d29237991f9b00cf7bd726a676bc000cba14f668be4eda00cd99215fbd177a300c9796ecd62e854a00cb35b10e692604100c5740a15ec636cb00c35b4c600f20f9300bbae68400c70841⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨480,89955,0xc912404ac9e814c000000000000000000000000000000000000c5bfff75ce4ad55000000000000000000000000000000000000bfef3576305755b00cfcdc4d92bdbfea00cb6e0ac549194e900cf42fd476ac71df00c9f087fde78af0900cd90d7262d72cf200c9174ad2a76466f00cba6f4cf523c79700c5eb07e30aa813900c9353f840a3f33c00c1a2b77c2bf8f5300c160e68c111a42400b90bd9d782098c0000000000000000000000000000000000000c9138e1321639a7000000000000000000000000000000000000c5c12a94c73113d000000000000000000000000000000000000bfe6e837a2afdee00cf25f641eb32ab900cb702dde236985400cd9d68865cb1d0800c9f33f7b729bae500cd0164671dc018400c9189cce031ca1500cb1127c292c087c00c5ec4e34aca0ac300c7924b4eb293f1b00c19ef0df28ea59100bfbbd43c219a74900b7dc1715b1cfc9e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨504,90921,0xcf5d6e4b9f2f09500c7f8c219117fa7300cde3042e1e6322d00c75177a3a805dc200cd26409a7bb4f9200c5725265f28915100cb2c5ba9e352f9600c3322fcaf107a9f00c797c589c81c5ce00bda8a9b10116bdf00bfc0138d597ac0400b5099bf3eefbe2e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,92219,0xc1ad96154d1c8fc00c1bab0c430346ce00c1c34c06bbcfe2d00bf200e63dfbbd7400bf4b5a587543d4700bf6405d5056f0e000b7aacee5a017f7900b9b8b7b479a7bbe00bb1e16662421a7f00c9a17cb915eba0900c547a032e5f0b2600c91b9045c229e8700c3ad8ec036b7a1500c7505a0342577f000c1c92917b118b1100c549a3c38875cef00bf73ad69d6a323900c1a1ec93c27b38a00bb465062af3b25800b9dfd256b3ecdef00b1b9ec55621d69c00c1ad96154d1c8fc00c1bab0c430346ce00c1c34c06bbcfe2d00bf200e63dfbbd7400bf4b5a587543d4700bf6405d5056f0e000b7aacee5a017f7900b9b8b7b479a7bbe00bb1e16662421a7f00c9a17cb915eba0900c547a032e5f0b2600c91b9045c229e8700c3ad8ec036b7a1500c7505a0342577f000c1c92917b118b1100c549a3c38875cef00bf73ad69d6a323900c1a1ec93c27b38a00bb465062af3b25800b9dfd256b3ecdef00b1b9ec55621d69c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨416,93075,0xbf0e0facae04ba700bf15872200fffc40000000000000000000bb80af794638e6500bbb4a9448a7d89b0000000000000000000b55ef6137d65ff600b73b2858cc7062b00c705a5ce730f34400c199113081cba5900c560821196a30e200c10a2b573ed582700c3a0a9ed285c0c100bf1ab97cd45886900c19f276bd2c52f300bbd73adbd4f619100bf1e40c6388913700b7aedb7c8e4802800b74b1ba1976dd2100af1113e536780370000000000000000000bf0e0facae04ba700bf15872200fffc40000000000000000000bb80af794638e6500bbb4a9448a7d89b0000000000000000000b55ef6137d65ff600b73b2858cc7062b00c705a5ce730f34400c199113081cba5900c560821196a30e200c10a2b573ed582700c3a0a9ed285c0c100bf1ab97cd45886900c19f276bd2c52f300bbd73adbd4f619100bf1e40c6388913700b7aedb7c8e4802800b74b1ba1976dd2100af1113e53678037⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨484,93049,0xbb5d212237fc2f6000000000000000000000000000000000000b90d40d98a0db3a000000000000000000000000000000000000b32ecc030f0d48600c345bd804109b8000bdfd51ee25bfbbd00c1b7c2e8648c73700bd4c8d8e7fcb06600c1059635d26816700bb6459abc8f835200bf07cfb9fd9411700b929b24681a85ce00bb709bfe2dddc1900b3ed788b6052ac600b39bb7fadff77f600ab3a32fb622bd7e000000000000000000000000000000000000bb5d212237fc2f6000000000000000000000000000000000000b90d40d98a0db3a000000000000000000000000000000000000b32ecc030f0d48600c345bd804109b8000bdfd51ee25bfbbd00c1b7c2e8648c73700bd4c8d8e7fcb06600c1059635d26816700bb6459abc8f835200bf07cfb9fd9411700b929b24681a85ce00bb709bfe2dddc1900b3ed788b6052ac600b39bb7fadff77f600ab3a32fb622bd7e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨573,92905,0xbf980064f989e9c00bb3f2cb91f0601e00bf13a715d4581d900b9a0fbf90b96ac900bd47450ec5f320c00b7bc755a0dbe42600bb45aacb937a8f100b565a02736b3e8100b7b200c46c8a8ec00aff8a9a029bda7000afd9bd7e02cc1af00a7418222e3d37c2⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨346,98424,0xb5229a90b90c69b00b52b6e8b5204f9200b5313ad56e9877800b16fbf403b33bfa00b1a65f06ed03ceb00b1c57ecabbbec398aa9fd65514bd5c7f00ad06d29be3ce84100ad58010048eaf0800bd6f6091ae599a700b7f92a06139fc4c00bbd34f48cccde9900b73610e0900a13a00bb03862398ee19e00b5352e11f97dd6f00b7dd4cf1e927d8b00b1d93ed98cca7f500b51e880818a0f2700ad89afff825c1c200ad3660d3d30410800a3e04e7b632c83f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨323,99622,0xb171f8dc290869200b17c0f62ada49750000000000000000000adf07346454ca6100af192f81bf8cc9a0000000000000000000a7a9fbeedc140c000a97b40c9ad7ef8800b9d7083d9df219200b53f8f07925abde00b92891c22cd128c00b384d4d4994c76100b74816d4e0cff1b00b18314b10314ca200b53286f032b61f100af2f1a1e7b1b92000b18d7187727dd4500ab043239b68abb600a9aff2403408d0f00a13d24e8a7cf49f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨383,99886,0xade52898105de5e000000000000000000000000000000000000ab5eb936480918f000000000000000000000000000000000000a5756e70f619fe000b72de1cf162efde00b195fa1a83a450900b57bd1d16a6ef1f00afee4d17dd555fc00b3a5b362af54fc400adeefeac67235c200b18d50a15bb1d5600ab8303f1cd0430a00af03be323d705e100a72c95db3bcda5700a71779ae65d9e59009d72fb2d9bb6f22⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨460,100174,0xb3882f2713a9d1400af04f9b61ac97e600b1ebacfd34022ee00ad3c7b6b83604f300b10f317049a958300ab39eb3f279fd3600adf60fc064535f800a7d7399b164697a00ab384162b8164d400a33b0608d263b2e00a34aaef27643616009987cc535c1bf0c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨329,101265,0xa76d55212278d4d00a77870de30d751f00a77fbc8dd5b577b00a3c4e6796cc69de00a503c4686dc9bef00a516c0368b8cbbd8a9d3b79a6b40a2a4009f406885900111f009fa1ed12a07b71100afffbf52b08dc7000ab4f4c6944eddd800af3c889fce38afa00a9905dcef11930b00ad562a5261e331b00a784b4feff15d4d00ab32e12c9abc6d800a522cc12368ddfe00a769a1e3bcd8a74009fdd9b95f49450e009f8d4cdc737865d009728750439ac389⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨301,102097,0xa3d34ce84bac41e00a3dffc8603ea3c30000000000000000000a1346e3a6cb91f000a15ccf6871b023d00000000000000000009b0af7533b2f48e009bd3c68243f4d7900ad46282567d444300a7a69661388c01a00ab90f2bfc8115b300a5f618b08bd009a00a9b16edec71dff400a3e8d0ba4b9e3ac00a78c87133365c5400a177a797f523d6000a3f9db8f4efe078009d3f19e4b939510009d172ec0273544d00938ae495a67783f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨360,102138,0xa134851730671860000000000000000000000000000000000009db780e4201ae9800000000000000000000000000000000000097d70245e6667e900a9a24ffe1ee775900a50cfbaed58ce7400a9017a7ec9eaccd00a34089d0622b85c00a71803baa9921ea00a13ab88196f108200a502eb42a95e44d009de42f51ea401b000a14db3d85b5771b009975f3906b6346b00996c4fea2b1da82008fd3e4140166a87⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102287,0xa710d1416eb637d00a15b9c329a0edf700a54f21060582ebf009f9d30852e3274600a36ab14dcef1d2e009d928acb50c423c00a14a122bb9681e6009b2a0029169f739009d95d173471defe00958f81f358069700095b3af283b5896d008bd04c843895953⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102952,0x99dd4fd249e840f0099eaf2e5a0d897d0099f40caa50e5bfa00972ad2b8d35d7cf0097537787dd152a800976a71958894b7d008f9c17e83527beb0091b43a16702bacd009313c68e057219100a36056b8a2c4148009dbfc522b857e1800a1acfce9b97f6aa009d07338b3b6b9e1009fc99b367e3a5d10099fa1382c688452009d96340add56d37009778e22b2f84d6f0099def25203199c000933858f9a99fa4d0091f299197c9f34800895ffc5b1079c84⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103192,0x97349e3890d852800973c98677eb88700000000000000000000939d0751c6366830093cf839efd6e78400000000000000000008d683fe5f8f746b008f4274469007a36009fbbbc9c7f433e4009b19afe50a854ff009f0e171961167b200994ba0ef4a1442c009d2215fe74963ce0097420f5c99e98a8009b087f3b291709b0093f08ae8e6fe2fb0097532cecab15317008facf78af98837d008f633729bc7466f0085e0646684b85ef⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102634,0x938a6085f53abec00000000000000000000000000000000000091177630c37a4bd0000000000000000000000000000000000008b035fc317468a9009d11136327da65400975aeb6693e5c88009b4e1d5d374ebb500959b05e57555fb1009969a96a1a86cf100939227962fbf12c00974ce40684639fa009133c54c32b80d10093a9185a426ceef008bc967f6752b074008b3f1c00fb9b7a7007f0dc93633cb2dc⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102573,0x9945f055570ca4300939db4b682d2a5e00978e0ca46c0f3790091e888fe8e71f9f0095aacc566900544008fd56fddc60712e00937d4a178bce3f9008d4e7414dc87684008fb80ad7b2e9747008746bc020b5d35500837b4a802b88287007789f75592db184⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,103905,0x8bcdf308b9c5a42008be3a76e912765c008beff17b7cb2aeb0087cedfd1c4d9cc200892069dfe7d58e700893c76d1929874e007daf24b25269b580081f48d1e432dea80083555b2cb78dbb900957c0b1f8cc97d6008fdfc3aa12838950093c73eafd335f46008f14747a3538e3f0091d5859026314d1008bf8512328a4689008f858ad38129fa300894e2f64a3f0a44008b7be20b148c33f00838b33ceeb630f9007b6d3ae5d1f2e2400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,105908,0x87e72ea1f0df03f0087fb7a38a522fea000000000000000000083eb7ff5763d3ae00852f5d608ac6f3800000000000000000007944c164f5dc481007f02138f14e31c70091a1dcdb11be441008d05a717ea39851008fea474daa3d022008b26bf73eb828cc008ded71c7bc0a9b00089047b2049c47f4008b93e1eb0028731008552eb6feff2b830087a2304798458ac007f98155c7381b030000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107227,0x85011f95f8c33e800000000000000000000000000000000000081164a008af7c2d000000000000000000000000000000000000754ee0af0bc406b008db8b92d890c96300891286e0e06a489008bfec2834726e760087314f5e418f2d90089fb61593e99b500085097cd13fe1f2e00879ad97e7d5a08a00814d017a0f2a8ac0083a63c15b987095007b34863ffbd87310000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108323,0x89c4095adf787120085185bab98df9c7008902b26b28847ae0083333c1e9ff48fe0085f6fc76a0261fa0081029e81a559e610083849a73a344b10007d1f35f085d36df007f5ad8b5b47b3a200719056ac5fe56310000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1336533450197932422138781606670166713817476896844025893786488905

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N70
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
